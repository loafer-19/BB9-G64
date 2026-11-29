/-
  BB9/TM.lean
  Minimal trusted computing base (TCB) for the 9-state 2-symbol Turing machine P6_G64:
  - Standard textbook `Int → Bool` blank-tape semantics (`StdCfg`, `stdStep`, `StdSteps`)
  - Universal `Σ ≤ S` theorem (`stdSteps_ge_of_hasAtLeastOnes`)
  - Functional stream-side semantics (`Cfg`, `step`, `Steps`, `Reaches`) with exact bisimulation `steps_toStd`
  - Universal finite-window reflection engine (`WinCfg`, `winRun`, `winRun_sound`)
-/

namespace BB9

/-! ### 1. Standard 9-state, 2-symbol Turing Machine Definition -/

inductive Q where
  | A | B | C | D | E | F | G | H | I
  deriving DecidableEq, Repr

inductive Dir where
  | L | R
  deriving DecidableEq, Repr

abbrev Sym := Bool
abbrev b0 : Sym := false
abbrev b1 : Sym := true

abbrev Trans := Option (Sym × Dir × Q)
abbrev TM := Q → Sym → Trans

/-- The 9-state, 2-symbol Turing machine `P6_G64`:
    `1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH---`
    Only `(Q.I, true)` halts. -/
def P6_G64 : TM
  | Q.A, false => some (b1, Dir.R, Q.C)
  | Q.A, true  => some (b1, Dir.R, Q.A)
  | Q.B, false => some (b1, Dir.R, Q.A)
  | Q.B, true  => some (b0, Dir.R, Q.G)
  | Q.C, false => some (b0, Dir.R, Q.D)
  | Q.C, true  => some (b0, Dir.L, Q.H)
  | Q.D, false => some (b0, Dir.L, Q.E)
  | Q.D, true  => some (b0, Dir.L, Q.D)
  | Q.E, false => some (b0, Dir.L, Q.F)
  | Q.E, true  => some (b1, Dir.L, Q.E)
  | Q.F, false => some (b1, Dir.R, Q.B)
  | Q.F, true  => some (b1, Dir.L, Q.F)
  | Q.G, false => some (b0, Dir.L, Q.D)
  | Q.G, true  => some (b0, Dir.R, Q.A)
  | Q.H, false => some (b1, Dir.L, Q.G)
  | Q.H, true  => some (b0, Dir.L, Q.I)
  | Q.I, false => some (b1, Dir.L, Q.H)
  | Q.I, true  => none

def fmtQ : Q → String
  | Q.A => "A" | Q.B => "B" | Q.C => "C"
  | Q.D => "D" | Q.E => "E" | Q.F => "F"
  | Q.G => "G" | Q.H => "H" | Q.I => "I"

def fmtTrans : Trans → String
  | none => "---"
  | some (w, d, q) =>
    (if w then "1" else "0") ++ (match d with | Dir.L => "L" | Dir.R => "R") ++ fmtQ q

def fmtTM (tm : TM) : String :=
  String.intercalate "_" <|
    [Q.A, Q.B, Q.C, Q.D, Q.E, Q.F, Q.G, Q.H, Q.I].map fun q =>
      fmtTrans (tm q false) ++ fmtTrans (tm q true)

theorem P6_G64_standard_string :
    fmtTM P6_G64 = "1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH---" := by
  rfl

/-! ### 2. Textbook `Int → Bool` Blank-Tape Semantics -/

structure StdCfg where
  state : Q
  head  : Int
  tape  : Int → Sym

def stdBlank : StdCfg := ⟨Q.A, 0, fun _ => b0⟩

def stdStep (tm : TM) (c : StdCfg) : Option StdCfg :=
  match tm c.state (c.tape c.head) with
  | none => none
  | some (w, d, q') =>
    let tape' : Int → Sym := fun i => if i = c.head then w else c.tape i
    let head' : Int := match d with | Dir.L => c.head - 1 | Dir.R => c.head + 1
    some ⟨q', head', tape'⟩

def stdHalted (tm : TM) (c : StdCfg) : Prop :=
  stdStep tm c = none

inductive StdSteps (tm : TM) : Nat → StdCfg → StdCfg → Prop where
  | refl (c : StdCfg) : StdSteps tm 0 c c
  | step {n : Nat} {c c1 c2 : StdCfg} :
      stdStep tm c = some c1 → StdSteps tm n c1 c2 → StdSteps tm (n + 1) c c2

/-- A tape has at least `N` ones if there exist `N` pairwise distinct integer
    coordinates where the tape holds `true` (1). -/
def HasAtLeastOnes (t : Int → Sym) (N : Nat) : Prop :=
  ∃ L : List Int, L.Nodup ∧ N ≤ L.length ∧ ∀ i ∈ L, t i = b1

/-- Helper: filtering out a single element from a nodup list reduces length by at most 1. -/
private theorem length_filter_ne_ge {α : Type} [DecidableEq α] (x : α) :
    ∀ L : List α, L.Nodup → L.length ≤ (L.filter (fun y => !decide (y = x))).length + 1
  | [], _ => by simp
  | a :: t, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    by_cases hax : a = x
    · subst hax
      have hnotmem : ∀ y ∈ t, (!decide (y = a)) = true := by
        intro y hy
        have hne : y ≠ a := fun h => hnd'.1 (h ▸ hy)
        simp [hne]
      have hfilt : t.filter (fun y => !decide (y = a)) = t := by
        clear hnd hnd'
        induction t with
        | nil => rfl
        | cons b bs ih =>
          have hb := hnotmem b (by simp)
          have hrest : ∀ y ∈ bs, (!decide (y = a)) = true := fun y hy => hnotmem y (by simp [hy])
          simp [List.filter, hb, ih hrest]
      simp [List.filter, hfilt]
    · have ih := length_filter_ne_ge x t hnd'.2
      have hdec : (!decide (a = x)) = true := by simp [hax]
      simp only [List.filter, hdec, List.length_cons]
      omega

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ L : List α, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    have ih := nodup_filter p t hnd'.2
    cases hp : p a
    · simp [List.filter, hp, ih]
    · simp only [List.filter, hp, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hmem
      exact hnd'.1 (List.mem_filter.mp hmem).1

/-- Universal Busy Beaver bound: starting from the all-zero blank tape,
    after `n` steps the tape can hold at most `n` ones (`Σ ≤ S`). -/
theorem ones_le_stdSteps (tm : TM) (n : Nat) (c : StdCfg)
    (h : StdSteps tm n stdBlank c) :
    ∀ L : List Int, L.Nodup → (∀ i ∈ L, c.tape i = b1) → L.length ≤ n := by
  have gen : ∀ (k : Nat) (c0 c1 : StdCfg), StdSteps tm k c0 c1 →
      ∀ L : List Int, L.Nodup → (∀ i ∈ L, c1.tape i = b1) →
        ∃ L0 : List Int, L0.Nodup ∧ L.length ≤ L0.length + k ∧ ∀ i ∈ L0, c0.tape i = b1 := by
    intro k c0 c1 hsteps
    induction hsteps with
    | refl c0 =>
      intro L hnd hall
      exact ⟨L, hnd, by omega, hall⟩
    | @step m c0 ca c2 hstep hrest ih =>
      intro L hnd hall
      obtain ⟨La, hnda, hlena, halla⟩ := ih L hnd hall
      let L0 := La.filter (fun y => !decide (y = c0.head))
      have hnd0 : L0.Nodup := nodup_filter _ La hnda
      have hlen0 : La.length ≤ L0.length + 1 := length_filter_ne_ge c0.head La hnda
      have hall0 : ∀ i ∈ L0, c0.tape i = b1 := by
        intro i hi
        have hpair := List.mem_filter.mp hi
        have hmem : i ∈ La := hpair.1
        have hne : i ≠ c0.head := by
          have := hpair.2
          simpa using this
        have ha1 : ca.tape i = b1 := halla i hmem
        unfold stdStep at hstep
        cases htr : tm c0.state (c0.tape c0.head) with
        | none => simp [htr] at hstep
        | some t =>
          rcases t with ⟨w, d, q'⟩
          simp [htr] at hstep
          subst hstep
          simpa [hne] using ha1
      exact ⟨L0, hnd0, by omega, hall0⟩
  intro L hnd hall
  obtain ⟨L0, _, hlen, hall0⟩ := gen n stdBlank c h L hnd hall
  cases L0 with
  | nil => simpa using hlen
  | cons x _ =>
    have hx := hall0 x (by simp)
    simp [stdBlank, b0, b1] at hx

theorem stdSteps_ge_of_hasAtLeastOnes (tm : TM) (n N : Nat) (c : StdCfg)
    (h : StdSteps tm n stdBlank c) (hones : HasAtLeastOnes c.tape N) :
    N ≤ n := by
  obtain ⟨L, hnd, hlen, hall⟩ := hones
  exact Nat.le_trans hlen (ones_le_stdSteps tm n c h L hnd hall)

/-! ### 3. Functional Stream-Side Representation -/

abbrev Side := Nat → Sym

def const0 : Side := fun _ => b0

def scons (b : Sym) (s : Side) : Side
  | 0     => b
  | n + 1 => s n

def stail (s : Side) : Side := fun n => s (n + 1)

infixr:67 " ▸ₛ " => scons

def sapp : List Sym → Side → Side
  | [], s      => s
  | b :: bs, s => b ▸ₛ sapp bs s

infixr:65 " ++ₛ " => sapp

def srep (xs : List Sym) : Nat → Side → Side
  | 0, s     => s
  | n + 1, s => xs ++ₛ srep xs n s

@[simp] theorem scons_zero (b : Sym) (s : Side) : (b ▸ₛ s) 0 = b := rfl
@[simp] theorem scons_succ (b : Sym) (s : Side) (n : Nat) : (b ▸ₛ s) (n + 1) = s n := rfl
@[simp] theorem stail_scons (b : Sym) (s : Side) : stail (b ▸ₛ s) = s := rfl
@[simp] theorem const0_apply (n : Nat) : const0 n = b0 := rfl
@[simp] theorem stail_const0 : stail const0 = const0 := rfl

theorem const0_unfold : const0 = b0 ▸ₛ const0 := by
  funext n; cases n <;> rfl

theorem scons_stail (s : Side) : s 0 ▸ₛ stail s = s := by
  funext n; cases n <;> rfl

@[simp] theorem sapp_nil (s : Side) : ([] ++ₛ s) = s := rfl
@[simp] theorem sapp_cons (b : Sym) (bs : List Sym) (s : Side) :
    ((b :: bs) ++ₛ s) = b ▸ₛ (bs ++ₛ s) := rfl

theorem sapp_append (xs ys : List Sym) (s : Side) :
    (xs ++ ys) ++ₛ s = xs ++ₛ (ys ++ₛ s) := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [sapp, ih]

@[simp] theorem srep_zero (xs : List Sym) (s : Side) : srep xs 0 s = s := rfl
@[simp] theorem srep_succ (xs : List Sym) (n : Nat) (s : Side) :
    srep xs (n + 1) s = xs ++ₛ srep xs n s := rfl

theorem srep_add (xs : List Sym) (m n : Nat) (s : Side) :
    srep xs (m + n) s = srep xs m (srep xs n s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, srep_succ, srep_succ, ih]

theorem srep_succ_right (xs : List Sym) (n : Nat) (s : Side) :
    srep xs (n + 1) s = srep xs n (xs ++ₛ s) := by
  rw [srep_add]; rfl

theorem srep_double (xs : List Sym) (n : Nat) (s : Side) :
    srep xs (2 * n) s = srep (xs ++ xs) n s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    rw [srep_succ, srep_succ, ih, ← sapp_append]
    rfl

theorem align_srep (x : Sym) (xs : List Sym) (n : Nat) (ys : Side) :
    srep (x :: xs) n (x ▸ₛ ys) = x ▸ₛ srep (xs ++ [x]) n ys := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [srep_succ, sapp_cons, ih]
    rw [sapp_append]
    rfl

theorem align_srep_const0 (xs : List Sym) (n : Nat) :
    srep (b0 :: xs) n const0 = b0 ▸ₛ srep (xs ++ [b0]) n const0 := by
  conv => lhs; rw [const0_unfold]
  exact align_srep b0 xs n const0

theorem const0_eq_srep0 (n : Nat) : const0 = srep [b0] n const0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [srep_succ, sapp_cons, sapp_nil, ← ih]
    exact const0_unfold

theorem srep_zeros_const0 (n : Nat) : srep [b0] n const0 = const0 :=
  (const0_eq_srep0 n).symm

theorem const0_eq_sapp_replicate (n : Nat) :
    const0 = List.replicate n b0 ++ₛ const0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, sapp_cons, ← ih]
    exact const0_unfold

theorem srep_singleton_eq_replicate (b : Sym) (n : Nat) (s : Side) :
    srep [b] n s = List.replicate n b ++ₛ s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [srep_succ, List.replicate_succ, sapp_cons, sapp_cons, sapp_nil, ih]

theorem zsnoc (n : Nat) (r : Side) : srep [b0] n (b0 ▸ₛ r) = b0 ▸ₛ srep [b0] n r :=
  align_srep b0 [] n r

/-! ### 4. Stream-Side Configuration, Multi-Step Relation & Bisimulation -/

structure Cfg where
  state : Q
  left  : Side
  cur   : Sym
  right : Side

def blankCfg : Cfg := ⟨Q.A, const0, b0, const0⟩

/-- Facing right: `cfgR q l r` places the head on `r 0` with right tail `stail r`. -/
abbrev cfgR (q : Q) (l r : Side) : Cfg := ⟨q, l, r 0, stail r⟩

/-- Facing left: `cfgL q l r` places the head on `l 0` with left tail `stail l`. -/
abbrev cfgL (q : Q) (l r : Side) : Cfg := ⟨q, stail l, l 0, r⟩

def step (tm : TM) (c : Cfg) : Option Cfg :=
  match tm c.state c.cur with
  | none => none
  | some (w, Dir.R, q') => some ⟨q', w ▸ₛ c.left, c.right 0, stail c.right⟩
  | some (w, Dir.L, q') => some ⟨q', stail c.left, c.left 0, w ▸ₛ c.right⟩

def isHalted (tm : TM) (c : Cfg) : Prop :=
  step tm c = none

inductive Steps (tm : TM) : Nat → Cfg → Cfg → Prop where
  | refl (c : Cfg) : Steps tm 0 c c
  | step {n : Nat} {c c1 c2 : Cfg} :
      step tm c = some c1 → Steps tm n c1 c2 → Steps tm (n + 1) c c2

def Reaches (tm : TM) (c1 c2 : Cfg) : Prop :=
  ∃ n, Steps tm n c1 c2

theorem Steps.trans {tm : TM} {m n : Nat} {a b c : Cfg}
    (h1 : Steps tm m a b) (h2 : Steps tm n b c) : Steps tm (m + n) a c := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact Steps.step hs (ih h2)

theorem Reaches.refl {tm : TM} (c : Cfg) : Reaches tm c c := ⟨0, Steps.refl c⟩

theorem Reaches.single {tm : TM} {a b : Cfg} (h : step tm a = some b) : Reaches tm a b :=
  ⟨1, Steps.step h (Steps.refl b)⟩

theorem Reaches.trans {tm : TM} {a b c : Cfg}
    (h1 : Reaches tm a b) (h2 : Reaches tm b c) : Reaches tm a c := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  exact ⟨m + n, hm.trans hn⟩

theorem Reaches.of_eq {tm : TM} {a b : Cfg} (h : a = b) : Reaches tm a b := by
  subst h; exact Reaches.refl a

/-- Exact translation from stream-side `Cfg` to textbook `StdCfg` at head position `h`. -/
def toStd (h : Int) (c : Cfg) : StdCfg where
  state := c.state
  head  := h
  tape  := fun i =>
    if i = h then c.cur
    else if h < i then c.right (i - h - 1).toNat
    else c.left (h - i - 1).toNat

theorem toStd_blank : toStd 0 blankCfg = stdBlank := by
  unfold toStd blankCfg stdBlank
  congr 1
  funext i
  by_cases h1 : i = 0
  · simp [h1]
  · by_cases h2 : (0 : Int) < i
    · simp [h1, h2]
    · simp [h1, h2]

theorem step_toStd (tm : TM) (h : Int) (c c' : Cfg) (hs : step tm c = some c') :
    ∃ h', stdStep tm (toStd h c) = some (toStd h' c') := by
  unfold step at hs
  unfold stdStep toStd
  simp only [↓reduceIte]
  cases htr : tm c.state c.cur with
  | none => simp [htr] at hs
  | some t =>
    rcases t with ⟨w, d, q'⟩
    cases d with
    | R =>
      simp only [htr, Option.some.injEq] at hs
      subst hs
      refine ⟨h + 1, ?_⟩
      simp only [Option.some.injEq]
      congr 1
      funext i
      by_cases hi1 : i = h + 1
      · subst hi1
        have hne : h + 1 ≠ h := by omega
        have hlt : h < h + 1 := by omega
        have hz : (h + 1 - h - 1).toNat = 0 := by omega
        simp [hne, hlt, hz]
      · by_cases hi2 : h + 1 < i
        · have hne : i ≠ h := by omega
          have hlt : h < i := by omega
          have hsub : (i - h - 1).toNat = (i - (h + 1) - 1).toNat + 1 := by omega
          simp [hi1, hi2, hne, hlt, hsub, stail]
        · by_cases hi3 : i = h
          · rw [hi3]
            have hnotlt : ¬ (h + 1 < h) := by omega
            have hne1 : h ≠ h + 1 := by omega
            have hz : (h + 1 - h - 1).toNat = 0 := by omega
            simp [hne1, hnotlt, hz, scons]
          · have hnotlt : ¬ (h < i) := by omega
            have hsub : (h + 1 - i - 1).toNat = (h - i - 1).toNat + 1 := by omega
            simp [hi1, hi2, hi3, hnotlt, hsub, scons]
    | L =>
      simp only [htr, Option.some.injEq] at hs
      subst hs
      refine ⟨h - 1, ?_⟩
      simp only [Option.some.injEq]
      congr 1
      funext i
      by_cases hi1 : i = h - 1
      · subst hi1
        have hne : h - 1 ≠ h := by omega
        have hnotlt : ¬ (h < h - 1) := by omega
        have hz : (h - (h - 1) - 1).toNat = 0 := by omega
        simp [hne, hnotlt, hz]
      · by_cases hi2 : h - 1 < i
        · by_cases hi3 : i = h
          · rw [hi3]
            have hne1 : h ≠ h - 1 := by omega
            have hlt1 : h - 1 < h := by omega
            have hz : (h - (h - 1) - 1).toNat = 0 := by omega
            simp [hne1, hlt1, hz, scons]
          · have hlt : h < i := by omega
            have hsub : (i - (h - 1) - 1).toNat = (i - h - 1).toNat + 1 := by omega
            simp [hi1, hi2, hi3, hlt, hsub, scons]
        · have hne : i ≠ h := by omega
          have hnotlt : ¬ (h < i) := by omega
          have hsub : (h - i - 1).toNat = (h - 1 - i - 1).toNat + 1 := by omega
          simp [hi1, hi2, hne, hnotlt, hsub, stail]

theorem steps_toStd (tm : TM) (n : Nat) (h : Int) (c c' : Cfg) (hs : Steps tm n c c') :
    ∃ h', StdSteps tm n (toStd h c) (toStd h' c') := by
  induction hs generalizing h with
  | refl c => exact ⟨h, StdSteps.refl (toStd h c)⟩
  | step h1 _ ih =>
    obtain ⟨h1', hs1⟩ := step_toStd tm h _ _ h1
    obtain ⟨h2', hs2⟩ := ih h1'
    exact ⟨h2', StdSteps.step hs1 hs2⟩

theorem halted_toStd (tm : TM) (h : Int) (c : Cfg) (hh : isHalted tm c) :
    stdHalted tm (toStd h c) := by
  unfold isHalted step at hh
  unfold stdHalted stdStep toStd
  simp only [↓reduceIte]
  cases htr : tm c.state c.cur with
  | none => rfl
  | some t =>
    rcases t with ⟨w, d, q'⟩
    cases d <;> simp [htr] at hh

/-! ### 5. One-Counting on a `Side` and Transfer to `StdCfg` -/

def SideHasOnes (s : Side) (M : Nat) : Prop :=
  ∃ L : List Nat, L.Nodup ∧ M ≤ L.length ∧ ∀ j ∈ L, s j = b1

theorem SideHasOnes.mono {s : Side} {M N : Nat} (h : SideHasOnes s N) (hle : M ≤ N) :
    SideHasOnes s M := by
  obtain ⟨L, hnd, hlen, hall⟩ := h
  exact ⟨L, hnd, Nat.le_trans hle hlen, hall⟩

private theorem nodup_map_injective {α β : Type} (f : α → β)
    (hinj : ∀ x y, f x = f y → x = y) :
    ∀ L : List α, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_injective f hinj t hnd'.2⟩
    intro hmem
    obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
    have hxa : x = a := hinj x a hfx
    exact hnd'.1 (hxa ▸ hx)

theorem SideHasOnes.scons (b : Sym) {s : Side} {M : Nat} (h : SideHasOnes s M) :
    SideHasOnes (b ▸ₛ s) M := by
  obtain ⟨L, hnd, hlen, hall⟩ := h
  refine ⟨L.map (· + 1), nodup_map_injective (· + 1) (fun x y hxy => by dsimp at hxy; omega) L hnd, ?_, ?_⟩
  · simpa using hlen
  · intro j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    exact hall k hk

theorem SideHasOnes.sapp (xs : List Sym) {s : Side} {M : Nat} (h : SideHasOnes s M) :
    SideHasOnes (xs ++ₛ s) M := by
  induction xs with
  | nil => exact h
  | cons b bs ih => exact ih.scons b

theorem SideHasOnes.srep_1100 (N : Nat) (s : Side) :
    SideHasOnes (srep [b1, b1, b0, b0] N s) N := by
  induction N with
  | zero => exact ⟨[], List.nodup_nil, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨L, hnd, hlen, hall⟩ := ih
    let L' := 0 :: L.map (· + 4)
    have hnd' : L'.Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, nodup_map_injective (· + 4) (fun x y hxy => by dsimp at hxy; omega) L hnd⟩
      intro hmem
      obtain ⟨k, _, hk⟩ := List.mem_map.mp hmem
      omega
    refine ⟨L', hnd', ?_, ?_⟩
    · simp only [L', List.length_cons, List.length_map]; omega
    · intro j hj
      simp only [L', List.mem_cons] at hj
      rcases hj with rfl | hmem
      · rfl
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
        exact hall k hk

theorem SideHasOnes.toStdRight (h : Int) (c : Cfg) {M : Nat} (ho : SideHasOnes c.right M) :
    HasAtLeastOnes (toStd h c).tape M := by
  obtain ⟨L, hnd, hlen, hall⟩ := ho
  let f : Nat → Int := fun j => h + 1 + Int.ofNat j
  have hinj : ∀ x y, f x = f y → x = y := by
    intro x y hxy; dsimp [f] at hxy; omega
  refine ⟨L.map f, nodup_map_injective f hinj L hnd, ?_, ?_⟩
  · simpa using hlen
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    unfold toStd
    have hne : f j ≠ h := by dsimp [f]; omega
    have hlt : h < f j := by dsimp [f]; omega
    have heq : (f j - h - 1).toNat = j := by dsimp [f]; omega
    simp [hne, hlt, heq, hall j hj]

/-! ### 6. Universal Finite-Window Reflection Engine (`winRun_sound`) -/

structure WinCfg where
  state : Q
  left  : List Sym   -- closest to head is list head
  cur   : Sym
  right : List Sym   -- closest to head is list head
  deriving DecidableEq, Repr

def winStep (tm : TM) (w : WinCfg) : Option WinCfg :=
  match tm w.state w.cur with
  | none => none
  | some (v, Dir.R, q') =>
    match w.right with
    | [] => none
    | r :: rs => some ⟨q', v :: w.left, r, rs⟩
  | some (v, Dir.L, q') =>
    match w.left with
    | [] => none
    | l :: ls => some ⟨q', ls, l, v :: w.right⟩

def winRun (tm : TM) : Nat → WinCfg → Option WinCfg
  | 0, w     => some w
  | n + 1, w =>
    match winStep tm w with
    | none    => none
    | some w' => winRun tm n w'

theorem winStep_sound (tm : TM) (w w' : WinCfg) (h : winStep tm w = some w') (L R : Side) :
    step tm ⟨w.state, w.left ++ₛ L, w.cur, w.right ++ₛ R⟩ =
    some ⟨w'.state, w'.left ++ₛ L, w'.cur, w'.right ++ₛ R⟩ := by
  unfold winStep at h
  unfold step
  cases htr : tm w.state w.cur with
  | none => simp [htr] at h
  | some t =>
    rcases t with ⟨v, d, q'⟩
    cases d with
    | R =>
      cases hr : w.right with
      | nil => simp [htr, hr] at h
      | cons r rs =>
        simp only [htr, hr, Option.some.injEq] at h
        subst h
        rfl
    | L =>
      cases hl : w.left with
      | nil => simp [htr, hl] at h
      | cons l ls =>
        simp only [htr, hl, Option.some.injEq] at h
        subst h
        rfl

theorem winRun_sound (tm : TM) (n : Nat) (w w' : WinCfg) (h : winRun tm n w = some w') (L R : Side) :
    Steps tm n ⟨w.state, w.left ++ₛ L, w.cur, w.right ++ₛ R⟩
               ⟨w'.state, w'.left ++ₛ L, w'.cur, w'.right ++ₛ R⟩ := by
  induction n generalizing w with
  | zero =>
    simp only [winRun, Option.some.injEq] at h
    subst h
    exact Steps.refl _
  | succ n ih =>
    unfold winRun at h
    cases hs : winStep tm w with
    | none => simp [hs] at h
    | some w1 =>
      simp only [hs] at h
      exact Steps.step (winStep_sound tm w w1 hs L R) (ih w1 h)

theorem winRun_reaches (tm : TM) (n : Nat) (w w' : WinCfg) (h : winRun tm n w = some w') (L R : Side) :
    Reaches tm ⟨w.state, w.left ++ₛ L, w.cur, w.right ++ₛ R⟩
               ⟨w'.state, w'.left ++ₛ L, w'.cur, w'.right ++ₛ R⟩ :=
  ⟨n, winRun_sound tm n w w' h L R⟩

end BB9
