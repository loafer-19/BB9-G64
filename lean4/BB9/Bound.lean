/-
  BB9/Bound.lean
  Clearing functions `U`, `W`, Knuth's up-arrow notation `arrow`, Graham's number `graham`,
  up-arrow lower bounds (`U_lower`), and the exact 3-adic power law `2 * U j x + 9 = 5 * 3^(M + 1)`.
-/

namespace BB9

/-! ### 1. Clearing Functions `U` and `W` -/

def iter : Nat → (Nat → Nat) → Nat → Nat
  | 0,     _, x => x
  | n + 1, g, x => g (iter n g x)

theorem iter_succ' (n : Nat) (g : Nat → Nat) (x : Nat) :
    iter (n + 1) g x = iter n g (g x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change g (iter (n + 1) g x) = g (iter n g (g x))
    rw [ih]

def UW : Nat → (Nat → Nat) × (Nat → Nat)
  | 0     => (fun x => 3 * x + 9, fun B => B)
  | j + 1 =>
    let p := UW j
    (fun x => iter (x + 2 - j) p.1 (p.2 3), fun B => p.1 (p.2 B))

def U (j : Nat) : Nat → Nat := (UW j).1
def W (j : Nat) : Nat → Nat := (UW j).2

theorem U_zero (x : Nat) : U 0 x = 3 * x + 9 := rfl
theorem U_succ (j x : Nat) : U (j + 1) x = iter (x + 2 - j) (U j) (W j 3) := rfl
theorem W_zero (B : Nat) : W 0 B = B := rfl
theorem W_succ (j B : Nat) : W (j + 1) B = U j (W j B) := rfl

theorem iter_lin (g : Nat → Nat) (hg : ∀ a, a + 1 ≤ g a) (n x : Nat) :
    x + n ≤ iter n g x := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    have h1 := hg (iter n g x)
    simp only [iter]
    omega

theorem UW_ge (j : Nat) : (∀ x, x + 1 ≤ U j x) ∧ (∀ B, B + j ≤ W j B) := by
  induction j with
  | zero =>
    constructor
    · intro x; rw [U_zero]; omega
    · intro B; rw [W_zero]; omega
  | succ j ih =>
    rcases ih with ⟨hU, hW⟩
    constructor
    · intro x
      rw [U_succ]
      have h1 := iter_lin (U j) hU (x + 2 - j) (W j 3)
      have h2 := hW 3
      omega
    · intro B
      rw [W_succ]
      have h1 := hW B
      have h2 := hU (W j B)
      omega

theorem U_ge (j x : Nat) : x + 1 ≤ U j x := (UW_ge j).1 x
theorem W_ge (j B : Nat) : B + j ≤ W j B := (UW_ge j).2 B

theorem iter_U_ge (j n x : Nat) : x + n ≤ iter n (U j) x :=
  iter_lin (U j) (U_ge j) n x

/-! ### 2. Exact 3-adic Power Law for `U j x` (`j ≥ 1`, `x ≥ j`) -/

theorem U_zero_3adic (x : Nat) : 2 * U 0 x + 9 = 3 * (2 * x + 9) := by
  rw [U_zero]; omega

theorem iter_U_zero_3adic (n x : Nat) : 2 * iter n (U 0) x + 9 = 3 ^ n * (2 * x + 9) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter]
    rw [U_zero_3adic, ih, Nat.pow_succ]
    rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ n)]

/-- Every clearing operation `U j x` at depth `j ≥ 1` with `j ≤ x` terminates via
    a final `Bk(1)` followed by `U 0` iterations, giving the EXACT identity
    `2 * U j x + 9 = 5 * 3 ^ (M + 1)` with `M ≥ x + 2`. -/
theorem U_pos_3adic (j : Nat) (hj : 1 ≤ j) :
    ∀ x, j ≤ x → ∃ M, x + 2 ≤ M ∧ 2 * U j x + 9 = 5 * 3 ^ (M + 1) := by
  induction j with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro x _
      rw [U_succ, W_zero]
      refine ⟨x + 2, by omega, ?_⟩
      rw [show x + 2 - 0 = x + 2 by omega]
      rw [iter_U_zero_3adic (x + 2) 3, Nat.pow_succ 3 (x + 2)]
      omega
    | succ k' =>
      intro x hx
      rw [U_succ]
      let t := x + 1 - (k' + 1)
      have ht : x + 2 - (k' + 1) = t + 1 := by dsimp [t]; omega
      rw [ht]
      simp only [iter]
      let y := iter t (U (k' + 1)) (W (k' + 1) 3)
      have hy_ge : x + 3 ≤ y := by
        have h1 := iter_U_ge (k' + 1) t (W (k' + 1) 3)
        have h2 := W_ge (k' + 1) 3
        dsimp [y, t] at h1 ⊢
        omega
      obtain ⟨M, hM_ge, hM_eq⟩ := ih (by omega) y (by omega)
      exact ⟨M, by omega, hM_eq⟩

/-- Lower-bounding the exact exponent `M` directly from a lower bound `3 ^ K ≤ B`. -/
theorem exp_ge_of_pow3_le {B M K : Nat}
    (heq : 2 * B + 9 = 5 * 3 ^ (M + 1)) (hB : 3 ^ K ≤ B) :
    K ≤ M + 1 := by
  by_cases h : K ≤ M + 1
  · exact h
  · have hle : M + 2 ≤ K := by omega
    have hpow : 3 ^ (M + 2) ≤ 3 ^ K := Nat.pow_le_pow_right (by omega) hle
    have h3 : 3 ^ (M + 2) = 3 ^ (M + 1) * 3 := Nat.pow_succ 3 (M + 1)
    omega

/-! ### 3. Knuth's Up-Arrow Notation & Graham's Number -/

/-- Knuth's up-arrow notation (structurally recursive on `k`):
    - `arrow 0 a b = a * b`
    - `arrow 1 a b = a ^ b`  (`a ↑ b`)
    - `arrow (k + 1) a 0 = 1`
    - `arrow (k + 1) a (b + 1) = arrow k a (arrow (k + 1) a b)` -/
def arrow : Nat → Nat → Nat → Nat
  | 0,     a, b => a * b
  | k + 1, a, b => iter b (arrow k a) 1

/-- Standard Graham sequence:
    - `graham 0 = 4`
    - `graham 1 = 3 ↑↑↑↑ 3`
    - `graham (n + 1) = 3 ↑^{graham n} 3`
    - `graham 64 = G_64` -/
def graham : Nat → Nat
  | 0     => 4
  | n + 1 => arrow (graham n) 3 3

theorem arrow_zero (a b : Nat) : arrow 0 a b = a * b := rfl
theorem arrow_succ_zero (k a : Nat) : arrow (k + 1) a 0 = 1 := rfl
theorem arrow_succ_succ (k a b : Nat) : arrow (k + 1) a (b + 1) = arrow k a (arrow (k + 1) a b) := rfl
theorem arrow_succ_iter (k a b : Nat) : arrow (k + 1) a b = iter b (arrow k a) 1 := rfl

theorem arrow_one_pow (a b : Nat) : arrow 1 a b = a ^ b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [arrow_succ_succ, ih, arrow_zero, Nat.pow_succ, Nat.mul_comm]

theorem iter_mono_n (g : Nat → Nat) (hg : ∀ x, x ≤ g x) {n m : Nat} (x : Nat) (h : n ≤ m) :
    iter n g x ≤ iter m g x := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [iter]
    exact Nat.le_trans ih (hg _)

theorem arrow_props (a : Nat) (ha : 2 ≤ a) (k : Nat) :
    (∀ x y, x ≤ y → arrow k a x ≤ arrow k a y) ∧
    (∀ x, 1 ≤ x → x + 1 ≤ arrow k a x) ∧
    (∀ x, x ≤ arrow k a x) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy; rw [arrow_zero, arrow_zero]; exact Nat.mul_le_mul_left a hxy
    · intro x hx
      rw [arrow_zero]
      have := Nat.mul_le_mul_right x ha
      omega
    · intro x
      rw [arrow_zero]
      have := Nat.mul_le_mul_right x ha
      omega
  | succ k ih =>
    rcases ih with ⟨hm, hs, hi⟩
    have hm' : ∀ x y, x ≤ y → arrow (k + 1) a x ≤ arrow (k + 1) a y := by
      intro x y hxy
      rw [arrow_succ_iter, arrow_succ_iter]
      exact iter_mono_n (arrow k a) hi 1 hxy
    have hs' : ∀ x, 1 ≤ x → x + 1 ≤ arrow (k + 1) a x := by
      intro x hx
      cases x with
      | zero => omega
      | succ x' =>
        induction x' with
        | zero =>
          rw [arrow_succ_succ, arrow_succ_zero]
          have := hs 1 (by omega)
          omega
        | succ x'' ihx =>
          rw [arrow_succ_succ]
          have hprev := ihx (by omega)
          have hstep := hs (arrow (k + 1) a (x'' + 1)) (by omega)
          omega
    refine ⟨hm', hs', ?_⟩
    intro x
    cases x with
    | zero => rw [arrow_succ_zero]; omega
    | succ x' => have := hs' (x' + 1) (by omega); omega

theorem arrow_mono {a k x y : Nat} (ha : 2 ≤ a) (hxy : x ≤ y) :
    arrow k a x ≤ arrow k a y :=
  (arrow_props a ha k).1 x y hxy

theorem arrow_gt {a k x : Nat} (ha : 2 ≤ a) (hx : 1 ≤ x) :
    x + 1 ≤ arrow k a x :=
  (arrow_props a ha k).2.1 x hx

theorem arrow_id {a k x : Nat} (ha : 2 ≤ a) :
    x ≤ arrow k a x :=
  (arrow_props a ha k).2.2 x

theorem arrow_one (k a : Nat) : arrow k a 1 = a := by
  induction k with
  | zero => rw [arrow_zero]; omega
  | succ k ih => rw [arrow_succ_succ, arrow_succ_zero, ih]

theorem arrow_level {a k x : Nat} (ha : 2 ≤ a) :
    arrow k a x ≤ arrow (k + 1) a x := by
  cases x with
  | zero =>
    rw [arrow_succ_zero]
    cases k with
    | zero => rw [arrow_zero]; omega
    | succ k => rw [arrow_succ_zero]; omega
  | succ x' =>
    rw [arrow_succ_succ]
    apply arrow_mono ha
    cases x' with
    | zero => rw [arrow_succ_zero]; omega
    | succ x'' => have := arrow_gt (k := k + 1) ha (x := x'' + 1) (by omega); omega

theorem arrow_level_le {a k k' x : Nat} (ha : 2 ≤ a) (h : k ≤ k') :
    arrow k a x ≤ arrow k' a x := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (arrow_level ha)

theorem arrow_3x (k z : Nat) : 3 * z ≤ arrow k 3 z := by
  induction k generalizing z with
  | zero => rw [arrow_zero]; omega
  | succ k ih =>
    cases z with
    | zero => rw [arrow_succ_zero]; omega
    | succ z' =>
      rw [arrow_succ_succ]
      have h1 := ih (arrow (k + 1) 3 z')
      cases z' with
      | zero => rw [arrow_succ_zero] at h1 ⊢; omega
      | succ z'' =>
        have h2 := arrow_gt (a := 3) (k := k + 1) (x := z'' + 1) (by omega) (by omega)
        omega

theorem arrow_succ3 {k : Nat} (hk : 1 ≤ k) (z : Nat) :
    3 * arrow k 3 z ≤ arrow k 3 (z + 1) := by
  cases k with
  | zero => omega
  | succ k' => rw [arrow_succ_succ]; exact arrow_3x k' _

theorem arrow_33 (k : Nat) : k + 9 ≤ arrow k 3 3 := by
  induction k with
  | zero => rw [arrow_zero]; omega
  | succ k ih =>
    rw [arrow_succ_succ, arrow_succ_succ, arrow_one]
    have h1 := arrow_gt (a := 3) (k := k) (x := arrow k 3 3) (by omega) (by omega)
    have h2 := arrow_mono (a := 3) (k := k) (x := 3) (y := arrow k 3 3) (by omega) (by omega)
    omega

theorem arrow_step (i A : Nat) (hA : 3 ≤ A) :
    arrow i 3 A + i + 1 ≤ arrow i 3 (A + 3) := by
  cases i with
  | zero => rw [arrow_zero, arrow_zero]; omega
  | succ i' =>
    have h1 := arrow_succ3 (k := i' + 1) (by omega) A
    have h2 := arrow_mono (a := 3) (k := i' + 1) (x := A + 1) (y := A + 3) (by omega) (by omega)
    have h3 := arrow_mono (a := 3) (k := i' + 1) (x := 3) (y := A) (by omega) hA
    have h4 := arrow_33 (i' + 1)
    omega

/-- Fundamental Ackermann / Knuth up-arrow lower bound for `U`:
    `3 ↑^i (y + 3 - i) ≤ U i y`. -/
theorem U_lower (i : Nat) : ∀ y, arrow i 3 (y + 3 - i) ≤ U i y := by
  induction i with
  | zero =>
    intro y
    rw [U_zero, arrow_zero]
    omega
  | succ i ih =>
    have hit : ∀ t, arrow (i + 1) 3 (t + 1) + i ≤ iter t (U i) (W i 3) := by
      intro t
      induction t with
      | zero =>
        simp only [iter]
        rw [arrow_one]
        have := W_ge i 3
        omega
      | succ t iht =>
        simp only [iter]
        rw [arrow_succ_succ]
        let A := arrow (i + 1) 3 (t + 1)
        let Y := iter t (U i) (W i 3)
        have hA : 3 ≤ A := by
          have := arrow_mono (a := 3) (k := i + 1) (x := 1) (y := t + 1) (by omega) (by omega)
          rw [arrow_one] at this
          exact this
        have h1 := ih Y
        have h2 := arrow_mono (a := 3) (k := i) (x := A + 3) (y := Y + 3 - i) (by omega) (by omega)
        have h3 := arrow_step i A hA
        dsimp [A, Y] at h1 h2 h3 ⊢
        omega
    intro y
    rw [U_succ]
    have h1 := hit (y + 2 - i)
    have h2 := arrow_mono (a := 3) (k := i + 1)
      (x := y + 3 - (i + 1)) (y := (y + 2 - i) + 1) (by omega) (by omega)
    omega

/-- Convenient growth lemma: `arrow 3 3 3 > 64`. -/
theorem arrow_3_3_3_gt_64 : 64 < arrow 3 3 3 := by
  have h1 : arrow 2 3 3 = 3 ^ 27 := by
    rw [arrow_succ_succ, arrow_succ_succ, arrow_one]
    rw [arrow_one_pow, arrow_one_pow]
  have h2 : arrow 3 3 3 = arrow 2 3 (arrow 2 3 3) := by
    rw [arrow_succ_succ, arrow_succ_succ, arrow_one]
  have h3 : arrow 2 3 3 ≤ arrow 3 3 3 := by
    rw [h2]
    exact arrow_id (a := 3) (k := 2) (by omega)
  have h4 : 64 < 3 ^ 27 := by decide
  omega

theorem graham_ge_4 (n : Nat) : 4 ≤ graham n := by
  induction n with
  | zero => simp [graham]
  | succ n ih =>
    simp only [graham]
    have := arrow_33 (graham n)
    omega

theorem arrow_3_ge_pow3 {k b : Nat} (hk : 1 ≤ k) : 3 ^ b ≤ arrow k 3 b := by
  rw [← arrow_one_pow]
  exact arrow_level_le (by omega) hk

theorem pow3_gt_double (n : Nat) : 2 * n + 10 ≤ 3 ^ (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.pow_succ]
    omega

end BB9
