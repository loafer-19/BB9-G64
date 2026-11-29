/-
  BB9/CoreRules.lean
  Core 7-state engine rules for `P6_G64` (isomorphic to `champ_231` under `A <-> B`),
  parameterized over an arbitrary right sentinel `tail : Side` so the EXACT SAME lemmas
  simultaneously prove:
  - standard list clearing `Kc ds a b` (`tail = b1 ▸ₛ const0`)
  - exhaustion `R4x : Kc (0^k) 0 b →* E(k, b + 1 - k)`
  - odd-tail `M5` clearing (`tail = b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R`) with ZERO touch on `R`!
-/
import BB9.TM
import BB9.Bound

namespace BB9

private theorem srep1_scons (b : Sym) (n : Nat) (s : Side) :
    srep [b] n (b ▸ₛ s) = b ▸ₛ srep [b] n s := by
  simpa using align_srep b [] n s

/-! ### 1. Atomic Crossings (`crA`, `crE`, `crF`) and Finite-Window Primitives -/

theorem crA (n : Nat) (l r : Side) :
    Reaches P6_G64 (cfgR Q.A l (srep [b1] n r)) (cfgR Q.A (srep [b1] n l) r) := by
  induction n generalizing l with
  | zero => exact Reaches.refl _
  | succ n ih =>
    simp only [srep_succ, sapp_cons, sapp_nil]
    have h1 : step P6_G64 (cfgR Q.A l (b1 ▸ₛ srep [b1] n r)) =
              some (cfgR Q.A (b1 ▸ₛ l) (srep [b1] n r)) := rfl
    have h2 := ih (b1 ▸ₛ l)
    rw [align_srep b1 [] n l] at h2
    exact (Reaches.single h1).trans h2

theorem crE (n : Nat) (l r : Side) :
    Reaches P6_G64 (cfgL Q.E (srep [b1] n l) r) (cfgL Q.E l (srep [b1] n r)) := by
  induction n generalizing r with
  | zero => exact Reaches.refl _
  | succ n ih =>
    simp only [srep_succ, sapp_cons, sapp_nil]
    have h1 : step P6_G64 (cfgL Q.E (b1 ▸ₛ srep [b1] n l) r) =
              some (cfgL Q.E (srep [b1] n l) (b1 ▸ₛ r)) := rfl
    have h2 := ih (b1 ▸ₛ r)
    rw [align_srep b1 [] n r] at h2
    exact (Reaches.single h1).trans h2

theorem crF (n : Nat) (l r : Side) :
    Reaches P6_G64 (cfgL Q.F (srep [b1] n l) r) (cfgL Q.F l (srep [b1] n r)) := by
  induction n generalizing r with
  | zero => exact Reaches.refl _
  | succ n ih =>
    simp only [srep_succ, sapp_cons, sapp_nil]
    have h1 : step P6_G64 (cfgL Q.F (b1 ▸ₛ srep [b1] n l) r) =
              some (cfgL Q.F (srep [b1] n l) (b1 ▸ₛ r)) := rfl
    have h2 := ih (b1 ▸ₛ r)
    rw [align_srep b1 [] n r] at h2
    exact (Reaches.single h1).trans h2

/-! ### 2. Small Finite-Window Core Steps (verified by pure kernel `rfl`) -/

private theorem win_E0_left (L R : Side) :
    Reaches P6_G64
      (cfgR Q.E (b0 ▸ₛ L) (b0 ▸ₛ R))
      (cfgR Q.A (b1 ▸ₛ b1 ▸ₛ L) R) := by
  -- 3 steps: E(0)->0LF, F(0)->1RB, B(0)->1RA
  have h1 : step P6_G64 ⟨Q.E, b0 ▸ₛ L, b0, R⟩ = some ⟨Q.F, L, b0, b0 ▸ₛ R⟩ := rfl
  have h2 : step P6_G64 ⟨Q.F, L, b0, b0 ▸ₛ R⟩ = some ⟨Q.B, b1 ▸ₛ L, b0, R⟩ := rfl
  have h3 : step P6_G64 ⟨Q.B, b1 ▸ₛ L, b0, R⟩ = some (cfgR Q.A (b1 ▸ₛ b1 ▸ₛ L) R) := rfl
  exact (Reaches.single h1).trans ((Reaches.single h2).trans (Reaches.single h3))

theorem win_A001_right (L R : Side) :
    Reaches P6_G64
      (cfgR Q.A L (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ R))
      (cfgL Q.E (b1 ▸ₛ L) (b0 ▸ₛ b0 ▸ₛ R)) := by
  -- 4 steps: A(0)->1RC, C(0)->0RD, D(1)->0LD, D(0)->0LE
  have h := winRun_reaches P6_G64 4
    ⟨Q.A, [], b0, [b0, b1]⟩
    ⟨Q.E, [], b1, [b0, b0]⟩
    rfl L R
  -- Wait: winRun stops with cur=b1, left=[], right=[b0, b0], which IS cfgL Q.E (b1 ▸ₛ L) (b0 ▸ₛ b0 ▸ₛ R)!
  simpa [cfgR, cfgL, sapp] using h

theorem win_A000_right (L R : Side) :
    Reaches P6_G64
      (cfgR Q.A L (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))
      (cfgL Q.F (b1 ▸ₛ L) (b0 ▸ₛ b0 ▸ₛ R)) := by
  -- 4 steps: A(0)->1RC, C(0)->0RD, D(0)->0LE, E(0)->0LF
  have h := winRun_reaches P6_G64 4
    ⟨Q.A, [], b0, [b0, b0]⟩
    ⟨Q.F, [], b1, [b0, b0]⟩
    rfl L R
  simpa [cfgR, cfgL, sapp] using h

theorem win_F011_left (L R : Side) :
    Reaches P6_G64
      (cfgL Q.F (b0 ▸ₛ L) (b1 ▸ₛ b1 ▸ₛ R))
      (cfgR Q.A (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) R) := by
  -- 3 steps: F(0)->1RB, B(1)->0RG, G(1)->0RA
  have h1 : step P6_G64 ⟨Q.F, L, b0, b1 ▸ₛ b1 ▸ₛ R⟩ = some ⟨Q.B, b1 ▸ₛ L, b1, b1 ▸ₛ R⟩ := rfl
  have h2 : step P6_G64 ⟨Q.B, b1 ▸ₛ L, b1, b1 ▸ₛ R⟩ = some ⟨Q.G, b0 ▸ₛ b1 ▸ₛ L, b1, R⟩ := rfl
  have h3 : step P6_G64 ⟨Q.G, b0 ▸ₛ b1 ▸ₛ L, b1, R⟩ = some (cfgR Q.A (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) R) := rfl
  exact (Reaches.single h1).trans ((Reaches.single h2).trans (Reaches.single h3))

/-! ### 3. Macro Core Rules (`MC`, `MCS`, `START`, `FW`, `FWS`, `TURN`, `BW`, `BWS`, `FINB`) -/

theorem MC (p : Nat) (r : Side) :
    Reaches P6_G64
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] p (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)))
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] (3 + p) (b0 ▸ₛ b0 ▸ₛ r))) := by
  have h1 : Reaches P6_G64
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] p (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)))
      (cfgR Q.A (b1 ▸ₛ b1 ▸ₛ const0) (srep [b1] p (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r))) := by
    conv => lhs; rw [const0_unfold]
    exact win_E0_left const0 _
  have h2 := crA p (b1 ▸ₛ b1 ▸ₛ const0) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)
  have h3 := win_A001_right (srep [b1] p (b1 ▸ₛ b1 ▸ₛ const0)) r
  have h4 := crE (3 + p) const0 (b0 ▸ₛ b0 ▸ₛ r)
  have heq_l : b1 ▸ₛ srep [b1] p (b1 ▸ₛ b1 ▸ₛ const0) = srep [b1] (3 + p) const0 := by
    rw [srep1_scons b1 p (b1 ▸ₛ const0), srep1_scons b1 p const0]
    rw [srep_add [b1] 3 p const0]
    rfl
  rw [heq_l] at h3
  have hfin : cfgL Q.E const0 (srep [b1] (3 + p) (b0 ▸ₛ b0 ▸ₛ r)) =
              cfgR Q.E const0 (b0 ▸ₛ srep [b1] (3 + p) (b0 ▸ₛ b0 ▸ₛ r)) := by
    conv => lhs; rw [const0_unfold]
    rfl
  rw [hfin] at h4
  exact h1.trans (h2.trans (h3.trans h4))

theorem MCS (q p : Nat) (r : Side) :
    Reaches P6_G64
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] p (b0 ▸ₛ b0 ▸ₛ srep [b1] q r)))
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] (3 * q + p) (b0 ▸ₛ b0 ▸ₛ r))) := by
  induction q generalizing p with
  | zero => simp; exact Reaches.refl _
  | succ q ih =>
    simp only [srep_succ, sapp_cons, sapp_nil]
    have h1 := MC p (srep [b1] q r)
    have h2 := ih (3 + p)
    rw [show 3 * q + (3 + p) = 3 * (q + 1) + p by omega] at h2
    exact h1.trans h2

theorem START (p : Nat) (r : Side) :
    Reaches P6_G64
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] p (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r)))
      (cfgL Q.F (b0 ▸ₛ const0) (srep [b1] (3 + p) (b0 ▸ₛ b0 ▸ₛ r))) := by
  have h1 : Reaches P6_G64
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] p (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r)))
      (cfgR Q.A (b1 ▸ₛ b1 ▸ₛ const0) (srep [b1] p (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r))) := by
    conv => lhs; rw [const0_unfold]
    exact win_E0_left const0 _
  have h2 := crA p (b1 ▸ₛ b1 ▸ₛ const0) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r)
  have h3 := win_A000_right (srep [b1] p (b1 ▸ₛ b1 ▸ₛ const0)) r
  have heq_l : b1 ▸ₛ srep [b1] p (b1 ▸ₛ b1 ▸ₛ const0) = srep [b1] (3 + p) const0 := by
    rw [srep1_scons b1 p (b1 ▸ₛ const0), srep1_scons b1 p const0]
    rw [srep_add [b1] 3 p const0]
    rfl
  rw [heq_l] at h3
  have h4 := crF (3 + p) const0 (b0 ▸ₛ b0 ▸ₛ r)
  have hfin : cfgL Q.F const0 (srep [b1] (3 + p) (b0 ▸ₛ b0 ▸ₛ r)) =
              cfgL Q.F (b0 ▸ₛ const0) (srep [b1] (3 + p) (b0 ▸ₛ b0 ▸ₛ r)) := by
    conv => lhs; rw [const0_unfold]
  rw [hfin] at h4
  exact h1.trans (h2.trans (h3.trans h4))

theorem FW (l : Side) (n : Nat) (r : Side) :
    Reaches P6_G64
      (cfgL Q.F (b0 ▸ₛ l) (srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r)))
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ r))) := by
  have hsplit : srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r) =
      b1 ▸ₛ b1 ▸ₛ srep [b1] n (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r) := by
    rw [show n + 2 = 2 + n by omega, srep_add]; rfl
  rw [hsplit]
  have h1 := win_F011_left l (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r))
  have h2 := crA n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ r)
  have h3 := win_A000_right (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ l)) r
  have h4 := crF (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ r)
  exact h1.trans (h2.trans (h3.trans h4))

theorem FWS (j : Nat) (l : Side) (n : Nat) (r : Side) :
    Reaches P6_G64
      (cfgL Q.F (b0 ▸ₛ l) (srep [b1] (j + (n + 1)) (srep [b0] (j + 2) r)))
      (cfgL Q.F (b0 ▸ₛ srep [b0, b1] j l) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ r))) := by
  induction j generalizing n r with
  | zero => simp; exact Reaches.refl _
  | succ j ih =>
    rw [show (j + 1) + (n + 1) = j + (n + 1 + 1) by omega]
    have hz : srep [b0] (j + 1 + 2) r = srep [b0] (j + 2) (b0 ▸ₛ r) := by
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, srep_succ_right]; rfl
    rw [hz]
    have h1 := ih (n + 1) (b0 ▸ₛ r)
    have h2 := FW (srep [b0, b1] j l) n r
    have hl : b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1] j l = b0 ▸ₛ srep [b0, b1] (j + 1) l := rfl
    rw [hl] at h2
    exact h1.trans h2

theorem TURN (l : Side) (n : Nat) (r : Side) :
    Reaches P6_G64
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ r)))
      (cfgL Q.F l (b1 ▸ₛ b0 ▸ₛ srep [b1] (5 + n) (b0 ▸ₛ b0 ▸ₛ r))) := by
  have hsplit : srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ r) =
      b1 ▸ₛ b1 ▸ₛ srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ r) := by
    rw [show n + 2 = 2 + n by omega, srep_add]; rfl
  rw [hsplit]
  have h1 := win_F011_left (b0 ▸ₛ b1 ▸ₛ l) (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ r))
  have h2 := crA n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ r)
  have h3 := win_A001_right (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l)) (b1 ▸ₛ r)
  have h4 := crE (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)
  -- E on 0 (left: 0, 1, 0, 1, l; right: 1^(n+1), 0, 0, 1, r) -> A on right with left: 1, 1, 1, 0, 1, l
  have h5 : Reaches P6_G64
      (cfgL Q.E (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)))
      (cfgR Q.A (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r))) := by
    -- E(0)->0LF, F(0)->1RB, B(0)->1RA (Wait: cur=0, left=[0,1,0,1,l], right=R!)
    -- E(0): w=0, L, F -> cur=0, left=[1,0,1,l], right=[0,R]
    -- F(0): w=1, R, B -> cur=0, left=[1,1,0,1,l], right=R
    -- B(0): w=1, R, A -> cur=R 0, left=[1,1,1,0,1,l], right=stail R!
    have s1 : step P6_G64 ⟨Q.E, b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l, b0, srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)⟩ =
              some ⟨Q.F, b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l, b0, b0 ▸ₛ srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)⟩ := rfl
    have s2 : step P6_G64 ⟨Q.F, b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l, b0, b0 ▸ₛ srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)⟩ =
              some ⟨Q.B, b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l, b0, srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)⟩ := rfl
    have s3 : step P6_G64 ⟨Q.B, b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l, b0, srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)⟩ =
              some (cfgR Q.A (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r))) := rfl
    exact (Reaches.single s1).trans ((Reaches.single s2).trans (Reaches.single s3))
  have h6 := crA (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ r)
  have h7 := win_A001_right (srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l)) r
  have heq_l : b1 ▸ₛ srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) =
               srep [b1] (5 + n) (b0 ▸ₛ b1 ▸ₛ l) := by
    rw [srep1_scons b1 (n + 1) (b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l),
        srep1_scons b1 (n + 1) (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l),
        srep1_scons b1 (n + 1) (b0 ▸ₛ b1 ▸ₛ l)]
    rw [show 5 + n = 4 + (n + 1) by omega, srep_add [b1] 4 (n + 1)]
    rfl
  rw [heq_l] at h7
  have h8 := crE (5 + n) (b0 ▸ₛ b1 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ r)
  -- Final 2 steps: E(0)->0LF onto 1, F(1)->1LF onto l
  have h9 : Reaches P6_G64
      (cfgL Q.E (b0 ▸ₛ b1 ▸ₛ l) (srep [b1] (5 + n) (b0 ▸ₛ b0 ▸ₛ r)))
      (cfgL Q.F l (b1 ▸ₛ b0 ▸ₛ srep [b1] (5 + n) (b0 ▸ₛ b0 ▸ₛ r))) := by
    have s1 : step P6_G64 ⟨Q.E, b1 ▸ₛ l, b0, srep [b1] (5 + n) (b0 ▸ₛ b0 ▸ₛ r)⟩ =
              some ⟨Q.F, l, b1, b0 ▸ₛ srep [b1] (5 + n) (b0 ▸ₛ b0 ▸ₛ r)⟩ := rfl
    have s2 : step P6_G64 ⟨Q.F, l, b1, b0 ▸ₛ srep [b1] (5 + n) (b0 ▸ₛ b0 ▸ₛ r)⟩ =
              some (cfgL Q.F l (b1 ▸ₛ b0 ▸ₛ srep [b1] (5 + n) (b0 ▸ₛ b0 ▸ₛ r))) := rfl
    exact (Reaches.single s1).trans (Reaches.single s2)
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans h9)))))))

theorem BW (l T : Side) :
    Reaches P6_G64
      (cfgL Q.F (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (b1 ▸ₛ b0 ▸ₛ T))
      (cfgL Q.F l (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ T)) := by
  -- 7 steps inside window + 1 step F(1)->1LF stepping onto l 0
  have h7 := winRun_reaches P6_G64 7
    ⟨Q.F, [b1, b0, b1], b0, [b1, b0]⟩
    ⟨Q.F, [], b1, [b0, b1, b1, b0, b0]⟩
    rfl l T
  have h1 : step P6_G64 ⟨Q.F, l, b1, b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ T⟩ =
            some (cfgL Q.F l (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ T)) := rfl
  exact (by simpa [cfgL, sapp] using h7 : Reaches P6_G64 _ _).trans (Reaches.single h1)

theorem BWS (i : Nat) (l T : Side) :
    Reaches P6_G64
      (cfgL Q.F (srep [b0, b1, b0, b1] i l) (b1 ▸ₛ b0 ▸ₛ T))
      (cfgL Q.F l (b1 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] i T)) := by
  induction i generalizing T with
  | zero => exact Reaches.refl _
  | succ i ih =>
    simp only [srep_succ, sapp_cons, sapp_nil]
    have h1 := BW (srep [b0, b1, b0, b1] i l) T
    have h2 := ih (b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ T)
    have hsr : srep [b1, b1, b0, b0] i (b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ T) =
               b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] i T := by
      have := (srep_succ_right [b1, b1, b0, b0] i T).symm
      simpa [srep_succ, sapp_cons, sapp_nil] using this
    rw [hsr] at h2
    exact h1.trans h2

theorem FINB (T : Side) :
    Reaches P6_G64
      (cfgL Q.F const0 (b1 ▸ₛ b0 ▸ₛ T))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ T)) := by
  have h5 := winRun_reaches P6_G64 5
    ⟨Q.F, [b0, b0], b0, [b1, b0]⟩
    ⟨Q.E, [b0], b0, [b1, b0, b0]⟩
    rfl const0 T
  have hL1 : ([b0, b0] ++ₛ const0) = const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold, ← const0_unfold]
  have hL2 : ([b0] ++ₛ const0) = const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold]
  have h0 : cfgL Q.F const0 (b1 ▸ₛ b0 ▸ₛ T) =
      ⟨Q.F, [b0, b0] ++ₛ const0, b0, [b1, b0] ++ₛ T⟩ := by
    rw [hL1]; rfl
  have h1 : cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ T) =
      ⟨Q.E, [b0] ++ₛ const0, b0, [b1, b0, b0] ++ₛ T⟩ := by
    rw [hL2]; rfl
  rw [h0, h1]
  exact h5

/-! ### 4. Parameterized List Representation `KcWith` & Unified `R23_gen` -/

def rgtWith (tail : Side) : List Nat → Side
  | []     => tail
  | d :: t => srep [b1] (2 * d) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t)

abbrev rgt (ds : List Nat) : Side := rgtWith (b1 ▸ₛ const0) ds

def KcWith (tail : Side) (ds : List Nat) (a b : Nat) : Cfg :=
  cfgR Q.E const0
    (b0 ▸ₛ srep [b1] (2 * b + 1)
      (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * a)
        (b0 ▸ₛ b0 ▸ₛ rgtWith tail ds)))

abbrev Kc (ds : List Nat) (a b : Nat) : Cfg := KcWith (b1 ▸ₛ const0) ds a b

theorem rgtWith_zeros (tail : Side) (k : Nat) (t : List Nat) :
    rgtWith tail (List.replicate k 0 ++ t) = srep [b0] (2 * k) (rgtWith tail t) := by
  rw [srep_double]
  simp only [List.cons_append, List.nil_append]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, rgtWith, Nat.mul_zero, srep_zero, srep_succ,
      sapp_cons, sapp_nil]
    rw [ih]

theorem rgtWith_ones (tail : Side) (k : Nat) (t : List Nat) :
    rgtWith tail (List.replicate k 1 ++ t) = srep [b1, b1, b0, b0] k (rgtWith tail t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, rgtWith, srep_succ, srep_zero, sapp_cons, sapp_nil]
    rw [ih]

theorem R1ITER (tail : Side) (a : Nat) (ds : List Nat) (b : Nat) :
    Reaches P6_G64 (KcWith tail ds a b) (KcWith tail ds 0 (b + 3 * a)) := by
  unfold KcWith
  have h := MCS (2 * a) (2 * b + 1) (b0 ▸ₛ b0 ▸ₛ rgtWith tail ds)
  rw [show 3 * (2 * a) + (2 * b + 1) = 2 * (b + 3 * a) + 1 by omega] at h
  exact h

/-- Universal `R23_gen` valid for ANY right sentinel `Z : Side` (zero touch on `Z`!). -/
theorem R23_gen (k b : Nat) (Z : Side) (hk : k ≤ b) :
    Reaches P6_G64
      (cfgR Q.E const0 (b0 ▸ₛ srep [b1] (2 * b + 1)
        (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b0] (2 * k) (b1 ▸ₛ b1 ▸ₛ Z))))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] k
        (srep [b1] (2 * (b + 3 - k)) (b0 ▸ₛ b0 ▸ₛ Z)))) := by
  have h1 := START (2 * b + 1) (b0 ▸ₛ srep [b0] (2 * k) (b1 ▸ₛ b1 ▸ₛ Z))
  have heq1 : 3 + (2 * b + 1) = (2 * k + 1) + ((2 * b + 2 - 2 * k) + 1) := by omega
  have hz3 : b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b0] (2 * k) (b1 ▸ₛ b1 ▸ₛ Z) =
             srep [b0] ((2 * k + 1) + 2) (b1 ▸ₛ b1 ▸ₛ Z) := by
    rw [show (2 * k + 1) + 2 = 3 + 2 * k by omega, srep_add]; rfl
  rw [heq1, hz3] at h1
  have h2 := FWS (2 * k + 1) const0 (2 * b + 2 - 2 * k) (b1 ▸ₛ b1 ▸ₛ Z)
  have heq2 : (2 * b + 2 - 2 * k) + 1 = (2 * b + 1 - 2 * k) + 2 := by omega
  have hl2 : b0 ▸ₛ srep [b0, b1] (2 * k + 1) const0 =
             b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1] (2 * k) const0 := by
    rw [show 2 * k + 1 = 1 + 2 * k by omega, srep_add]; rfl
  rw [heq2, hl2] at h2
  rw [heq2] at h1
  have h3 := TURN (srep [b0, b1] (2 * k) const0) (2 * b + 1 - 2 * k) Z
  rw [srep_double [b0, b1] k const0] at h2 h3
  simp only [List.cons_append, List.nil_append] at h2 h3
  have h4 := BWS k const0 (srep [b1] (5 + (2 * b + 1 - 2 * k)) (b0 ▸ₛ b0 ▸ₛ Z))
  have h5 := FINB (srep [b1, b1, b0, b0] k (srep [b1] (5 + (2 * b + 1 - 2 * k)) (b0 ▸ₛ b0 ▸ₛ Z)))
  have heq5 : 5 + (2 * b + 1 - 2 * k) = 2 * (b + 3 - k) := by omega
  rw [heq5] at h3 h4 h5
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

theorem R2 (tail : Side) (y : Nat) (t : List Nat) (b : Nat) :
    Reaches P6_G64 (KcWith tail ((y + 1) :: t) 0 b) (KcWith tail (y :: t) (b + 3) 0) := by
  have h := R23_gen 0 b (srep [b1] (2 * y) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t)) (Nat.zero_le b)
  unfold KcWith
  simp only [Nat.mul_zero, srep_zero, Nat.sub_zero, rgtWith] at h ⊢
  have hy : srep [b1] (2 * (y + 1)) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t) =
            b1 ▸ₛ b1 ▸ₛ srep [b1] (2 * y) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t) := by
    rw [show 2 * (y + 1) = 2 + 2 * y by omega, srep_add]; rfl
  rw [hy]
  exact h

theorem R3 (tail : Side) (k y : Nat) (t : List Nat) (b : Nat) (hk : k + 1 ≤ b) :
    Reaches P6_G64
      (KcWith tail (List.replicate (k + 1) 0 ++ (y + 1) :: t) 0 b)
      (KcWith tail (List.replicate k 1 ++ (b + 2 - k) :: y :: t) 1 0) := by
  unfold KcWith
  rw [rgtWith_zeros, rgtWith_ones]
  simp only [Nat.mul_zero, srep_zero, rgtWith]
  have hy : srep [b1] (2 * (y + 1)) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t) =
            b1 ▸ₛ b1 ▸ₛ srep [b1] (2 * y) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t) := by
    rw [show 2 * (y + 1) = 2 + 2 * y by omega, srep_add]; rfl
  rw [hy]
  have h := R23_gen (k + 1) b (srep [b1] (2 * y) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t)) hk
  rw [show b + 3 - (k + 1) = b + 2 - k by omega] at h
  have h11 : srep [b1, b1, b0, b0] (k + 1)
      (srep [b1] (2 * (b + 2 - k)) (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * y) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t))) =
      b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] k
      (srep [b1] (2 * (b + 2 - k)) (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * y) (b0 ▸ₛ b0 ▸ₛ rgtWith tail t))) := rfl
  rw [h11] at h
  exact h

/-! ### 5. Exhaustion Phase `R4x : Kc (0^k) 0 b →* Ecfg k (b + 1 - k)` -/

/-- Canonical exhaustion configuration `E(k, N)`:
    `0^∞ (10)^{2k-1} 11 00 1 [C>1] 1 00 (1100)^N 1 0^∞`
    In left-reversed stream notation (closest to head first):
    left = `1 ▸ₛ 0 ▸ₛ 0 ▸ₛ 1 ▸ₛ 1 ▸ₛ 0 ▸ₛ 1 ▸ₛ (1010)^{k-1} ▸ₛ ...` = `1 ▸ₛ 0 ▸ₛ 0 ▸ₛ 1 ▸ₛ srep [1,0,1,0] k const0`!
    (Matches `C231_rules3.v`'s `cfin k b` bit-for-bit!) -/
def Ecfg (k : Nat) (R : Side) : Cfg :=
  cfgR Q.C (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b1, b0, b1, b0] k const0)
           (b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)

private theorem TURN4 (l : Side) (n : Nat) :
    Reaches P6_G64
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ l) (srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0)))
      (cfgL Q.F (b0 ▸ₛ l) (srep [b1] (5 + n) const0)) := by
  have hsplit : srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0) =
      b1 ▸ₛ b1 ▸ₛ srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0) := by
    rw [show n + 2 = 2 + n by omega, srep_add]; rfl
  rw [hsplit]
  have h1 := win_F011_left (b0 ▸ₛ l) (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0))
  have h2 := crA n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0)
  have h3 := win_A001_right (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ l)) const0
  have h4 := crE (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ const0)
  -- E(0) on [0, 1, 0, l] -> 3 steps to A on right with left = [1, 1, 1, 0, l]
  have h5 : Reaches P6_G64
      (cfgL Q.E (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ l) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ const0)))
      (cfgR Q.A (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ const0))) := by
    have s1 : step P6_G64 ⟨Q.E, b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ l, b0, srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ const0)⟩ =
              some ⟨Q.F, b1 ▸ₛ b0 ▸ₛ l, b0, b0 ▸ₛ srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ const0)⟩ := rfl
    have s2 : step P6_G64 ⟨Q.F, b1 ▸ₛ b0 ▸ₛ l, b0, b0 ▸ₛ srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ const0)⟩ =
              some ⟨Q.B, b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l, b0, srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ const0)⟩ := rfl
    have s3 : step P6_G64 ⟨Q.B, b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l, b0, srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ const0)⟩ =
              some (cfgR Q.A (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ const0))) := rfl
    exact (Reaches.single s1).trans ((Reaches.single s2).trans (Reaches.single s3))
  have h6 := crA (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l) (b0 ▸ₛ b0 ▸ₛ const0)
  have h7 : Reaches P6_G64
      (cfgR Q.A (srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l)) (b0 ▸ₛ b0 ▸ₛ const0))
      (cfgL Q.F (b1 ▸ₛ srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l)) const0) := by
    have hw := win_A000_right (srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l)) const0
    have hc1 : b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ const0 = b0 ▸ₛ b0 ▸ₛ const0 :=
      congrArg (scons b0) (congrArg (scons b0) const0_unfold.symm)
    have hc2 : b0 ▸ₛ b0 ▸ₛ const0 = const0 := by
      rw [congrArg (scons b0) const0_unfold.symm, ← const0_unfold]
    conv at hw => arg 2; rw [hc1]
    conv at hw => arg 3; rw [hc2]
    exact hw
  have heq_l : b1 ▸ₛ srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l) =
               srep [b1] (5 + n) (b0 ▸ₛ l) := by
    rw [srep1_scons b1 (n + 1) (b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ l),
        srep1_scons b1 (n + 1) (b1 ▸ₛ b0 ▸ₛ l),
        srep1_scons b1 (n + 1) (b0 ▸ₛ l)]
    rw [show 5 + n = 4 + (n + 1) by omega, srep_add [b1] 4 (n + 1)]
    rfl
  rw [heq_l] at h7
  have h8 := crF (5 + n) (b0 ▸ₛ l) const0
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))

private theorem FWZ (l : Side) (n : Nat) :
    Reaches P6_G64
      (cfgL Q.F (b0 ▸ₛ l) (srep [b1] (n + 2) const0))
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (srep [b1] (n + 1) const0)) := by
  have h := FW l n const0
  have hc1 : b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ const0 = const0 := by
    rw [← const0_unfold, ← const0_unfold, ← const0_unfold]
  have hc2 : b0 ▸ₛ b0 ▸ₛ const0 = const0 := by
    rw [← const0_unfold, ← const0_unfold]
  rw [hc1, hc2] at h
  exact h

private theorem FWZS (j : Nat) (l : Side) (n : Nat) :
    Reaches P6_G64
      (cfgL Q.F (b0 ▸ₛ l) (srep [b1] (j + (n + 1)) const0))
      (cfgL Q.F (b0 ▸ₛ srep [b0, b1] j l) (srep [b1] (n + 1) const0)) := by
  induction j generalizing n with
  | zero => simp; exact Reaches.refl _
  | succ j ih =>
    rw [show (j + 1) + (n + 1) = j + (n + 1 + 1) by omega]
    have h1 := ih (n + 1)
    have h2 := FWZ (srep [b0, b1] j l) n
    have hl : b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1] j l = b0 ▸ₛ srep [b0, b1] (j + 1) l := rfl
    rw [hl] at h2
    exact h1.trans h2

private theorem END2 (l : Side) :
    Reaches P6_G64
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ l) (b1 ▸ₛ const0))
      (cfgL Q.F l (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0)) := by
  -- 6 steps inside window padding right const0 with zeros, then 1 final step F(1)->1LF onto l
  have h6 := winRun_reaches P6_G64 6
    ⟨Q.F, [b0, b1], b0, [b1, b0, b0, b0]⟩
    ⟨Q.F, [], b1, [b0, b1, b0, b0, b0, b0]⟩
    rfl l const0
  have hc : ([b1, b0, b0, b0] ++ₛ const0) = b1 ▸ₛ const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold, ← const0_unfold, ← const0_unfold]
  have hc2 : ([b0, b1, b0, b0, b0, b0] ++ₛ const0) = b0 ▸ₛ b1 ▸ₛ const0 := by
    simp only [sapp_cons, sapp_nil]
    rw [← const0_unfold, ← const0_unfold, ← const0_unfold, ← const0_unfold]
  rw [hc, hc2] at h6
  have h1 : step P6_G64 ⟨Q.F, l, b1, b0 ▸ₛ b1 ▸ₛ const0⟩ =
            some (cfgL Q.F l (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0)) := rfl
  exact (by simpa [cfgL, sapp] using h6 : Reaches P6_G64 _ _).trans (Reaches.single h1)

theorem FIN (L T : Side) :
    Reaches P6_G64
      (cfgL Q.F (b1 ▸ₛ b0 ▸ₛ L) (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ T))
      (cfgR Q.C (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) (b1 ▸ₛ T)) := by
  have h5 := winRun_reaches P6_G64 5
    ⟨Q.F, [b0], b1, [b1, b0, b1]⟩
    ⟨Q.C, [b1, b0, b0, b1], b1, []⟩
    rfl L T
  simpa [cfgL, cfgR, sapp] using h5

theorem R4x (k b : Nat) (hk : k ≤ b) :
    Reaches P6_G64
      (Kc (List.replicate k 0) 0 b)
      (Ecfg k (srep [b1, b1, b0, b0] (b + 1 - k) (b1 ▸ₛ const0))) := by
  unfold Kc KcWith
  have hr : rgtWith (b1 ▸ₛ const0) (List.replicate k 0) = srep [b0] (2 * k) (b1 ▸ₛ const0) := by
    have := rgtWith_zeros (b1 ▸ₛ const0) k []
    simpa [rgtWith] using this
  rw [hr]
  simp only [Nat.mul_zero, srep_zero]
  have h1 := START (2 * b + 1) (b0 ▸ₛ srep [b0] (2 * k) (b1 ▸ₛ const0))
  have heq1 : 3 + (2 * b + 1) = (2 * k + 1) + ((2 * b + 2 - 2 * k) + 1) := by omega
  have hz3 : b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b0] (2 * k) (b1 ▸ₛ const0) =
             srep [b0] ((2 * k + 1) + 2) (b1 ▸ₛ const0) := by
    rw [show (2 * k + 1) + 2 = 3 + 2 * k by omega, srep_add]; rfl
  rw [heq1, hz3] at h1
  have h2 := FWS (2 * k + 1) const0 (2 * b + 2 - 2 * k) (b1 ▸ₛ const0)
  have heq2 : (2 * b + 2 - 2 * k) + 1 = (2 * b + 1 - 2 * k) + 2 := by omega
  have hl2 : b0 ▸ₛ srep [b0, b1] (2 * k + 1) const0 =
             b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1] (2 * k) const0 := by
    rw [show 2 * k + 1 = 1 + 2 * k by omega, srep_add]; rfl
  rw [heq2, hl2] at h2
  rw [heq2] at h1
  have h3 := TURN4 (b1 ▸ₛ srep [b0, b1] (2 * k) const0) (2 * b + 1 - 2 * k)
  have heq3 : 5 + (2 * b + 1 - 2 * k) = (4 + (2 * b + 1 - 2 * k)) + 1 := by omega
  rw [heq3] at h3
  have h4 := FWZS (4 + (2 * b + 1 - 2 * k)) (b1 ▸ₛ srep [b0, b1] (2 * k) const0) 0
  have hl4 : b0 ▸ₛ srep [b0, b1] (4 + (2 * b + 1 - 2 * k)) (b1 ▸ₛ srep [b0, b1] (2 * k) const0) =
      b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1] (3 + (2 * b + 1 - 2 * k)) (b1 ▸ₛ srep [b0, b1] (2 * k) const0) := by
    rw [show 4 + (2 * b + 1 - 2 * k) = 1 + (3 + (2 * b + 1 - 2 * k)) by omega, srep_add]; rfl
  rw [hl4] at h4
  simp only [Nat.zero_add, srep_succ, srep_zero, sapp_cons, sapp_nil] at h4
  have h5 := END2 (srep [b0, b1] (3 + (2 * b + 1 - 2 * k)) (b1 ▸ₛ srep [b0, b1] (2 * k) const0))
  have heq5 : 3 + (2 * b + 1 - 2 * k) = 2 * (b + 2 - k) := by omega
  rw [heq5, srep_double [b0, b1] (b + 2 - k)] at h5
  have h6 := BWS (b + 2 - k) (b1 ▸ₛ srep [b0, b1] (2 * k) const0) (b1 ▸ₛ const0)
  rw [srep_double [b0, b1] k const0] at h6
  simp only [List.cons_append, List.nil_append] at h6
  rw [align_srep_const0 [b1, b0, b1] k] at h6
  have heq6 : b + 2 - k = (b + 1 - k) + 1 := by omega
  conv at h6 => arg 3; rw [heq6]
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h6
  have h6_out : srep [b1, b1, b0, b0] ((b + 1 - k) + 1) (b1 ▸ₛ const0) =
      b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] (b + 1 - k) (b1 ▸ₛ const0) := rfl
  rw [h6_out] at h6
  have h5' : Reaches P6_G64
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1, b0, b1] (b + 2 - k) (b1 ▸ₛ srep [b0, b1] (2 * k) const0)) (b1 ▸ₛ const0))
      (cfgL Q.F (srep [b0, b1, b0, b1] (b + 2 - k) (b1 ▸ₛ srep [b0, b1] (2 * k) const0)) (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0)) := by
    simpa [List.cons_append, List.nil_append] using h5
  rw [srep_double [b0, b1] k const0] at h5'
  simp only [List.cons_append, List.nil_append] at h5'
  rw [align_srep_const0 [b1, b0, b1] k] at h5'
  simp only [List.cons_append, List.nil_append] at h5'
  have h4' : Reaches P6_G64
      (cfgL Q.F (b0 ▸ₛ b1 ▸ₛ srep [b0, b1] (2 * k) const0) (srep [b1] ((4 + (2 * b + 1 - 2 * k)) + 1) const0))
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1, b0, b1] (b + 2 - k) (b1 ▸ₛ b0 ▸ₛ srep [b1, b0, b1, b0] k const0)) (b1 ▸ₛ const0)) := by
    have hl_eq : srep [b0, b1] (3 + (2 * b + 1 - 2 * k)) (b1 ▸ₛ srep [b0, b1] (2 * k) const0) =
        srep [b0, b1, b0, b1] (b + 2 - k) (b1 ▸ₛ b0 ▸ₛ srep [b1, b0, b1, b0] k const0) := by
      rw [heq5, srep_double [b0, b1] (b + 2 - k), srep_double [b0, b1] k const0]
      simp only [List.cons_append, List.nil_append]
      rw [align_srep_const0 [b1, b0, b1] k]
      rfl
    have hr_eq : srep [b1] ((4 + (2 * b + 1 - 2 * k)) + 1) const0 =
        b1 ▸ₛ srep [b1] (4 + (2 * b + 1 - 2 * k)) const0 := rfl
    rw [hr_eq, ← hl_eq]
    exact h4
  have h7 := FIN (srep [b1, b0, b1, b0] k const0)
                 (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] (b + 1 - k) (b1 ▸ₛ const0))
  exact h1.trans (h2.trans (h3.trans (h4'.trans (h5'.trans (h6.trans h7)))))

/-! ### 6. Machine-Level List Clearing (`CH`, `CLW_gen`, `CDP`, `clear_ones`) over arbitrary `tail` -/

theorem replicate_snoc (x : Nat) (n : Nat) (Us : List Nat) :
    List.replicate n x ++ x :: Us = List.replicate (n + 1) x ++ Us := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, ih]
    conv => rhs; rw [List.replicate_succ, List.cons_append]

theorem CH (tail : Side) (v : Nat) (Us : List Nat) (B : Nat) :
    Reaches P6_G64 (KcWith tail (v :: Us) 0 B) (KcWith tail (0 :: Us) 0 (iter v (U 0) B)) := by
  induction v generalizing B with
  | zero => exact Reaches.refl _
  | succ v ih =>
    have h1 := R2 tail v Us B
    have h2 := R1ITER tail (B + 3) (v :: Us) 0
    rw [show 0 + 3 * (B + 3) = U 0 B by rw [U_zero]; omega] at h2
    have h3 := ih (U 0 B)
    rw [← iter_succ'] at h3
    exact h1.trans (h2.trans h3)

def CDPst (tail : Side) (m : Nat) : Prop :=
  ∀ v Us B, m ≤ B →
    Reaches P6_G64
      (KcWith tail (List.replicate m 0 ++ v :: Us) 0 B)
      (KcWith tail (List.replicate (m + 1) 0 ++ Us) 0 (iter v (U m) B))

theorem CLW_gen (tail : Side) (i : Nat) (hc : ∀ m, m ≤ i → CDPst tail m) :
    ∀ q m v Us B, m + q = i →
      Reaches P6_G64
        (KcWith tail (List.replicate m 0 ++ List.replicate q 1 ++ v :: Us) 0 (W m B))
        (KcWith tail (List.replicate (i + 1) 0 ++ Us) 0 (iter v (U i) (W i B))) := by
  intro q
  induction q with
  | zero =>
    intro m v Us B hmq
    have hmi : m = i := by omega
    subst hmi
    simp only [List.replicate_zero, List.append_nil]
    exact hc m (Nat.le_refl _) v Us (W m B) (by have := W_ge m B; omega)
  | succ q ih =>
    intro m v Us B hmq
    simp only [List.replicate_succ, List.append_assoc, List.cons_append]
    have h1 := hc m (by omega) 1 (List.replicate q 1 ++ v :: Us) (W m B)
      (by have := W_ge m B; omega)
    simp only [iter] at h1
    rw [← W_succ] at h1
    have h2 := ih (m + 1) v Us B (by omega)
    simp only [List.append_assoc] at h2
    exact h1.trans h2

theorem CDP_all (tail : Side) (i : Nat) : ∀ m, m ≤ i → CDPst tail m := by
  induction i with
  | zero =>
    intro m hm v Us B _
    have hm0 : m = 0 := by omega
    subst hm0
    exact CH tail v Us B
  | succ i ih =>
    intro m hm
    by_cases hle : m ≤ i
    · exact ih m hle
    · have hmi : m = i + 1 := by omega
      subst hmi
      intro v
      induction v with
      | zero =>
        intro Us B _
        simp only [iter]
        rw [replicate_snoc]
        exact Reaches.refl _
      | succ w ihw =>
        intro Us B hB
        have h1 := R3 tail i w Us B hB
        have h2 := R1ITER tail 1 (List.replicate i 1 ++ (B + 2 - i) :: w :: Us) 0
        have h3 := CLW_gen tail i ih i 0 (B + 2 - i) (w :: Us) 3 (by omega)
        simp only [List.replicate_zero, List.nil_append, W_zero] at h3
        rw [show 0 + 3 * 1 = 3 by omega] at h2
        rw [← U_succ] at h3
        have h4 := ihw Us (U (i + 1) B) (by have := U_ge (i + 1) B; omega)
        rw [← iter_succ'] at h4
        exact h1.trans (h2.trans (h3.trans h4))

theorem CDP (tail : Side) (m : Nat) : CDPst tail m :=
  CDP_all tail m m (Nat.le_refl _)

/-- Clear any positive list prefix `ps` followed by arbitrary suffix `Us`, keeping `B` ≥ depth. -/
theorem clear_pos_prefix (tail : Side) (ps : List Nat) (hpos : ∀ d ∈ ps, 1 ≤ d)
    (m : Nat) (Us : List Nat) (B : Nat) (hB : m ≤ B) :
    ∃ B', B + ps.length ≤ B' ∧
      Reaches P6_G64
        (KcWith tail (List.replicate m 0 ++ ps ++ Us) 0 B)
        (KcWith tail (List.replicate (m + ps.length) 0 ++ Us) 0 B') := by
  induction ps generalizing m B with
  | nil =>
    refine ⟨B, by simp, ?_⟩
    simpa using Reaches.refl _
  | cons d ds ih =>
    have hd : 1 ≤ d := hpos d (by simp)
    have hds : ∀ x ∈ ds, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    simp only [List.cons_append, List.append_assoc]
    have h1 := CDP tail m d (ds ++ Us) B hB
    let B1 := iter d (U m) B
    have hB1 : B + d ≤ B1 := iter_U_ge m d B
    obtain ⟨B', hB', h2⟩ := ih hds (m + 1) B1 (by omega)
    refine ⟨B', by simp only [List.length_cons]; omega, ?_⟩
    rw [show m + (d :: ds).length = m + 1 + ds.length by simp; omega]
    simp only [List.append_assoc] at h1 h2 ⊢
    exact h1.trans h2

/-- Universal round-list clearing theorem for every round `r ≥ 2`:
    Given `Kc (ps ++ 0 :: List.replicate q 1) a0 0` with `a0 ≥ 1`, `ps` non-empty and all ≥ 1,
    and `q ≥ 1`, let `k = ps.length + 1 + q` (so `k ≥ 3`). Then `P6_G64` clears the entire list
    to `Kc (List.replicate k 0) 0 B_end` such that:
    1. `arrow (k - 1) 3 5 ≤ B_end` (and `k + 5 ≤ B_end`),
    2. `∃ M, 2 * B_end + 9 = 5 * 3 ^ (M + 1)` (exact 3-adic power law!). -/
theorem clear_round_list (ps : List Nat) (hps_ne : 1 ≤ ps.length)
    (hpos : ∀ d ∈ ps, 1 ≤ d) (q : Nat) (hq : 1 ≤ q) (a0 : Nat) (ha0 : 1 ≤ a0) :
    let k := ps.length + 1 + q
    ∃ B_end M,
      arrow (k - 1) 3 5 ≤ B_end ∧
      k + 5 ≤ B_end ∧
      2 * B_end + 9 = 5 * 3 ^ (M + 1) ∧
      Reaches P6_G64
        (Kc (ps ++ 0 :: List.replicate q 1) a0 0)
        (Kc (List.replicate k 0) 0 B_end) := by
  intro k
  have h1 := R1ITER (b1 ▸ₛ const0) a0 (ps ++ 0 :: List.replicate q 1) 0
  have h1' : Reaches P6_G64
      (Kc (ps ++ 0 :: List.replicate q 1) a0 0)
      (Kc (List.replicate 0 0 ++ ps ++ (0 :: List.replicate q 1)) 0 (3 * a0)) := by
    simpa [Kc] using h1
  obtain ⟨B1, hB1, h2⟩ := clear_pos_prefix (b1 ▸ₛ const0) ps hpos 0 (0 :: List.replicate q 1) (3 * a0) (by omega)
  simp only [Nat.zero_add] at h2
  -- Absorb the isolated 0
  rw [replicate_snoc 0 ps.length (List.replicate q 1)] at h2
  -- Split off the final 1 from `List.replicate q 1`
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hrep1 : List.replicate (q' + 1) 1 = List.replicate q' 1 ++ [1] := by
    have := replicate_snoc 1 q' []
    simpa using this.symm
  rw [hrep1] at h1'
  rw [hrep1, ← List.append_assoc] at h2
  have hones_pos : ∀ d ∈ List.replicate q' 1, 1 ≤ d := by
    intro d hd; rw [(List.mem_replicate.mp hd).2]; exact Nat.le_refl 1
  obtain ⟨B_mid, hB_mid, h3⟩ := clear_pos_prefix (b1 ▸ₛ const0) (List.replicate q' 1) hones_pos
    (ps.length + 1) [1] B1 (by omega)
  simp only [List.length_replicate] at hB_mid h3
  -- Clear the final 1 at depth `j = ps.length + 1 + q' = k - 1 ≥ 2`
  let j := ps.length + 1 + q'
  have hj_eq : j = k - 1 := by dsimp [j, k]; omega
  have hj_ge : 2 ≤ j := by dsimp [j]; omega
  have hBmid_ge : j + 2 ≤ B_mid := by dsimp [j]; omega
  have h4 := CDP (b1 ▸ₛ const0) j 1 [] B_mid (by omega)
  simp only [iter, List.append_nil] at h4
  let B_end := U j B_mid
  obtain ⟨M, _, h3adic⟩ := U_pos_3adic j (by omega) B_mid (by omega)
  have hlow1 : arrow j 3 (B_mid + 3 - j) ≤ B_end := U_lower j B_mid
  have hlow5 : arrow j 3 5 ≤ B_end :=
    Nat.le_trans (arrow_mono (a := 3) (k := j) (by omega) (by omega)) hlow1
  have hlow_k : k + 5 ≤ B_end := by
    have h33 := arrow_33 j
    have h35 := arrow_mono (a := 3) (k := j) (x := 3) (y := 5) (by omega) (by omega)
    dsimp [j, k] at h33 h35 hlow5 ⊢
    omega
  refine ⟨B_end, M, ?_, hlow_k, h3adic, ?_⟩
  · rw [← hj_eq]; exact hlow5
  · rw [show k = j + 1 by dsimp [j, k]; omega, hrep1]
    exact h1'.trans (h2.trans (h3.trans h4))

/-- Generic odd/even `D_gen` step:
    `[E>0] 100 1^u 00 11 Z →* [E>0] 100 1^(3*u + 6) 00 Z` for ANY `u : Nat` and ANY `Z : Side`. -/
theorem D_gen (u : Nat) (Z : Side) :
    Reaches P6_G64
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] u (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (3 * u + 6) (b0 ▸ₛ b0 ▸ₛ Z))) := by
  have h1 := MCS u 1 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  have h2 := START (3 * u + 1) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  have h3 := FW const0 (3 * u + 2) (b1 ▸ₛ b1 ▸ₛ Z)
  have h4 := TURN const0 (3 * u + 1) Z
  have h5 := FINB (srep [b1] (5 + (3 * u + 1)) (b0 ▸ₛ b0 ▸ₛ Z))
  rw [show 3 + (3 * u + 1) = (3 * u + 2) + 2 by omega] at h2
  rw [show (3 * u + 2) + 1 = (3 * u + 1) + 2 by omega] at h3
  rw [show 5 + (3 * u + 1) = 3 * u + 6 by omega] at h4 h5
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Iterate `D_gen` `t` times on `1^(2*t)`:
    `[E>0] 100 1^u 00 1^(2*t) Z →* [E>0] 100 1^(iter t (fun x => 3*x + 6) u) 00 Z`. -/
theorem D_gen_iter (t u : Nat) (Z : Side) :
    Reaches P6_G64
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] u (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * t) Z)))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (iter t (fun x => 3 * x + 6) u) (b0 ▸ₛ b0 ▸ₛ Z))) := by
  induction t generalizing u with
  | zero => exact Reaches.refl _
  | succ t ih =>
    have hsp : srep [b1] (2 * (t + 1)) Z = b1 ▸ₛ b1 ▸ₛ srep [b1] (2 * t) Z := by
      rw [show 2 * (t + 1) = 2 + 2 * t by omega, srep_add]; rfl
    rw [hsp]
    have h1 := D_gen u (srep [b1] (2 * t) Z)
    have h2 := ih (3 * u + 6)
    rw [← iter_succ'] at h2
    exact h1.trans h2

end BB9
