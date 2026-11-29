/-
  BB9/GadgetRules.lean
  All H/I gadget lemmas for `P6_G64`:
  - Lemma 2 (`entry_lemma`): `Ecfg (m + 3) R →* Scfg m R` (all `m ≥ 0`, zero touch on `R`)
  - Unified `EAT_1` and `TURN_ODD_core` / `TURN_ODD_to_C1`
  - Lemma 3 (`B1_E0_21`, `L3_trans`, `L3_halt` unconditional HALT at `I1`!)
  - Lemma 4 (`M5_clear`, `M5_to_Ecfg`, `step_down`, `exit_m1`, `exit_m2`)
  - Complete round transition theorems (`round_halt_mod0`, `round_step_mod1`, `round_step_mod2`)
-/
import BB9.CoreRules

namespace BB9

/-! ### 1. Intermediate State `Scfg` and Lemma 2 (`entry_lemma`) -/

def Scfg (m : Nat) (R : Side) : Cfg :=
  cfgR Q.E const0
    (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 13
      (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] m
        (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)))

private theorem win_ENT_INIT (L R : Side) :
    Reaches P6_G64
      ⟨Q.C, [b1, b0, b0, b1, b1, b0, b1] ++ₛ L, b1, [b1, b0, b0] ++ₛ R⟩
      ⟨Q.D, [b1, b1] ++ₛ L, b0, [b0, b1, b1, b1, b0, b0, b0, b0] ++ₛ R⟩ :=
  winRun_reaches P6_G64 19
    ⟨Q.C, [b1, b0, b0, b1, b1, b0, b1], b1, [b1, b0, b0]⟩
    ⟨Q.D, [b1, b1], b0, [b0, b1, b1, b1, b0, b0, b0, b0]⟩
    rfl L R

private theorem win_Z_ENTRY (L R : Side) :
    Reaches P6_G64
      ⟨Q.D, [b1, b1, b0, b1, b0, b1] ++ₛ L, b0, R⟩
      ⟨Q.D, [b1, b1] ++ₛ L, b0, [b0, b1, b1, b0] ++ₛ R⟩ :=
  winRun_reaches P6_G64 8
    ⟨Q.D, [b1, b1, b0, b1, b0, b1], b0, []⟩
    ⟨Q.D, [b1, b1], b0, [b0, b1, b1, b0]⟩
    rfl L R

private theorem Z_ENTRY_iter (r : Nat) (L R : Side) :
    Reaches P6_G64
      ⟨Q.D, [b1, b1] ++ₛ srep [b0, b1, b0, b1] r L, b0, R⟩
      ⟨Q.D, [b1, b1] ++ₛ L, b0, srep [b0, b1, b1, b0] r R⟩ := by
  induction r generalizing R with
  | zero => exact Reaches.refl _
  | succ r ih =>
    simp only [srep_succ]
    have h1 : Reaches P6_G64
        ⟨Q.D, [b1, b1] ++ₛ ([b0, b1, b0, b1] ++ₛ srep [b0, b1, b0, b1] r L), b0, R⟩
        ⟨Q.D, [b1, b1] ++ₛ srep [b0, b1, b0, b1] r L, b0, [b0, b1, b1, b0] ++ₛ R⟩ := by
      simpa [sapp_append] using win_Z_ENTRY (srep [b0, b1, b0, b1] r L) R
    have h2 := ih ([b0, b1, b1, b0] ++ₛ R)
    rw [← srep_succ_right [b0, b1, b1, b0] r R] at h2
    exact h1.trans h2

private theorem win_ENT_FIN (R : Side) :
    Reaches P6_G64
      ⟨Q.D, [b1, b1] ++ₛ const0, b0, [b0, b1, b1, b0, b0, b1, b1, b0, b0] ++ₛ R⟩
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 13 (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))) := by
  have h := winRun_reaches P6_G64 149
    ⟨Q.D, [b1, b1] ++ List.replicate 12 b0, b0, [b0, b1, b1, b0, b0, b1, b1, b0, b0]⟩
    ⟨Q.E, [b0, b0, b0], b0, [b1, b0, b0] ++ List.replicate 13 b1 ++ [b0, b0, b0, b0]⟩
    rfl const0 R
  have hL1 : ([b1, b1] ++ List.replicate 12 b0) ++ₛ const0 = [b1, b1] ++ₛ const0 := by
    rw [sapp_append, ← const0_eq_sapp_replicate 12]
  have hL2 : [b0, b0, b0] ++ₛ const0 = const0 := by
    simp only [sapp_cons, sapp_nil]
    rw [← const0_unfold, ← const0_unfold, ← const0_unfold]
  have hR2 : ([b1, b0, b0] ++ List.replicate 13 b1 ++ [b0, b0, b0, b0]) ++ₛ R =
             b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 13 (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) := by
    rw [sapp_append, sapp_append, ← srep_singleton_eq_replicate b1 13]
    rfl
  rw [hL1, hL2, hR2] at h
  exact h

/-- Lemma 2 (`Entry`): for ALL `m ≥ 0` and ANY right side `R` (zero touch on `R`),
    `Ecfg (m + 3) R →* Scfg m R`. -/
theorem entry_lemma (m : Nat) (R : Side) :
    Reaches P6_G64 (Ecfg (m + 3) R) (Scfg m R) := by
  unfold Ecfg Scfg
  have hL : b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b1, b0, b1, b0] (m + 3) const0 =
            [b1, b0, b0, b1, b1, b0, b1] ++ₛ srep [b0, b1, b0, b1] (m + 2) const0 := by
    rw [srep_succ]
    simp only [sapp_cons, sapp_nil]
    have ha := align_srep_const0 [b1, b0, b1] (m + 2)
    simp only [List.cons_append, List.nil_append] at ha
    rw [← ha]
  have h0 : cfgR Q.C (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b1, b0, b1, b0] (m + 3) const0)
                     (b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) =
            ⟨Q.C, [b1, b0, b0, b1, b1, b0, b1] ++ₛ srep [b0, b1, b0, b1] (m + 2) const0,
             b1, [b1, b0, b0] ++ₛ R⟩ := by
    rw [hL]; rfl
  rw [h0]
  have h1 := win_ENT_INIT (srep [b0, b1, b0, b1] (m + 2) const0) R
  have h2 := Z_ENTRY_iter (m + 2) const0 ([b0, b1, b1, b1, b0, b0, b0, b0] ++ₛ R)
  have hR_align : srep [b0, b1, b1, b0] (m + 2) ([b0, b1, b1, b1, b0, b0, b0, b0] ++ₛ R) =
      [b0, b1, b1, b0, b0, b1, b1, b0, b0] ++ₛ
        srep [b1, b1, b0, b0] m (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) := by
    have ha := align_srep b0 [b1, b1, b0] (m + 2)
      (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)
    simp only [List.cons_append, List.nil_append] at ha
    simpa [sapp_cons, sapp_nil, srep_succ] using ha
  rw [hR_align] at h2
  have h3 := win_ENT_FIN (srep [b1, b1, b0, b0] m (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))
  exact h1.trans (h2.trans h3)

/-! ### 2. Unified Odd-Turn Primitive (`EAT_1`, `TURN_ODD_core`, `TURN_ODD_to_C1`) -/

/-- Universal `EAT_1` sweep (zero touch on `L` and `R`):
    `(0 0 1 L) <F 1^(n + 2) 00 1 0 R →* (0 1 L) <F 1^(n + 5) 00 R`. -/
theorem EAT_1 (L : Side) (n : Nat) (R : Side) :
    Reaches P6_G64
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) (srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ R)))
      (cfgL Q.F (b0 ▸ₛ b1 ▸ₛ L) (srep [b1] (n + 5) (b0 ▸ₛ b0 ▸ₛ R))) := by
  have hsplit : srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ R) =
      b1 ▸ₛ b1 ▸ₛ srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ R) := by
    rw [show n + 2 = 2 + n by omega, srep_add]; rfl
  rw [hsplit]
  have h1 := win_F011_left (b0 ▸ₛ b1 ▸ₛ L) (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ R))
  have h2 := crA n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ R)
  have h3 := win_A001_right (srep [b1] n (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L)) (b0 ▸ₛ R)
  have h4 := crE (n + 1) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)
  have h5 : Reaches P6_G64
      (cfgL Q.E (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)))
      (cfgR Q.A (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))) := by
    have s1 : step P6_G64 ⟨Q.E, b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L, b0, srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)⟩ =
              some ⟨Q.F, b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L, b0, b0 ▸ₛ srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)⟩ := rfl
    have s2 : step P6_G64 ⟨Q.F, b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L, b0, b0 ▸ₛ srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)⟩ =
              some ⟨Q.B, b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L, b0, srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)⟩ := rfl
    have s3 : step P6_G64 ⟨Q.B, b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L, b0, srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)⟩ =
              some (cfgR Q.A (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) (srep [b1] (n + 1) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))) := rfl
    exact (Reaches.single s1).trans ((Reaches.single s2).trans (Reaches.single s3))
  have h6 := crA (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)
  have h7 := win_A000_right (srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L)) R
  have heq_l : b1 ▸ₛ srep [b1] (n + 1) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ L) =
               srep [b1] (n + 5) (b0 ▸ₛ b1 ▸ₛ L) := by
    have hs1 : ∀ s, srep [b1] (n + 1) (b1 ▸ₛ s) = b1 ▸ₛ srep [b1] (n + 1) s := fun s => by
      simpa using align_srep b1 [] (n + 1) s
    rw [hs1, hs1, hs1]
    rw [show n + 5 = 4 + (n + 1) by omega, srep_add [b1] 4 (n + 1)]
    rfl
  rw [heq_l] at h7
  have h8 := crF (n + 5) (b0 ▸ₛ b1 ▸ₛ L) (b0 ▸ₛ b0 ▸ₛ R)
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))

/-- Core odd-turn shared by L3.3, L3.4, StepDown, m=1, and m=2! -/
theorem TURN_ODD_core (L : Side) (n : Nat) (Z : Side) :
    Reaches P6_G64
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ L)
        (srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)))
      (cfgL Q.F (b1 ▸ₛ L)
        (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (n + 5) (b0 ▸ₛ b0 ▸ₛ Z))) := by
  have h1 := EAT_1 L n (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  have h2 := FWS 3 (b1 ▸ₛ L) (n + 1) (b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 + (n + 1 + 1) = n + 5 by omega] at h2
  have hz5 : srep [b0] (3 + 2) (b1 ▸ₛ b1 ▸ₛ Z) =
             b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z := rfl
  rw [hz5] at h2
  have h3 := TURN (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ L) n Z
  have h4 := BW (b1 ▸ₛ L) (srep [b1] (5 + n) (b0 ▸ₛ b0 ▸ₛ Z))
  rw [show 5 + n = n + 5 by omega] at h3 h4
  have hl2 : b0 ▸ₛ srep [b0, b1] 3 (b1 ▸ₛ L) =
             b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ L := rfl
  rw [hl2] at h2
  exact h1.trans (h2.trans (h3.trans h4))

theorem TURN_ODD_to_Ecfg (m n : Nat) (Z : Side) :
    Reaches P6_G64
      (cfgL Q.F (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1] (2 * m) const0)
        (srep [b1] (n + 2) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)))
      (Ecfg m (srep [b1] (n + 5) (b0 ▸ₛ b0 ▸ₛ Z))) := by
  have h1 := TURN_ODD_core (srep [b0, b1] (2 * m) const0) n Z
  have hL : srep [b0, b1] (2 * m) const0 = b0 ▸ₛ srep [b1, b0, b1, b0] m const0 := by
    rw [srep_double [b0, b1] m const0]
    simp only [List.cons_append, List.nil_append]
    rw [align_srep_const0 [b1, b0, b1] m]
    rfl
  conv at h1 => arg 3; rw [hL]
  have h2 := FIN (srep [b1, b0, b1, b0] m const0)
                 (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (n + 5) (b0 ▸ₛ b0 ▸ₛ Z))
  exact h1.trans h2

/-! ### 3. Lemma 3 (`B1` + `E0^21` + `L3_trans` + `L3_halt`) -/

/-- `fun x => 3 * x + 6` preserves evenness for any number of iterations! -/
theorem iter_D_even (t u : Nat) :
    ∃ u', iter t (fun x => 3 * x + 6) (2 * u) = 2 * u' := by
  induction t with
  | zero => exact ⟨u, rfl⟩
  | succ t ih =>
    obtain ⟨u', hu'⟩ := ih
    refine ⟨3 * u' + 3, ?_⟩
    simp only [iter, hu']
    omega

/-- Combined `B1` + `E0^21` valid for BOTH `m = 0` and `m ≥ 1` (zero touch on `Z'`). -/
theorem B1_E0_21 (Z' : Side) :
    ∃ U0, Reaches P6_G64
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 13 (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z')))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * U0) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ Z'))) := by
  have h1 := MCS 13 1 (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z')
  rw [show 3 * 13 + 1 = 40 by omega] at h1
  have h2 := START 40 (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z')
  rw [show 3 + 40 = 3 + (39 + 1) by omega] at h2
  have h3 := FWS 3 const0 39 (b1 ▸ₛ b1 ▸ₛ Z')
  have hz3 : srep [b0] (3 + 2) (b1 ▸ₛ b1 ▸ₛ Z') =
             b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z' := rfl
  have hl3 : b0 ▸ₛ srep [b0, b1] 3 const0 =
             b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0 := rfl
  rw [hz3, hl3] at h3
  conv at h3 => arg 3; rw [show 39 + 1 = 38 + 2 by omega]
  have h4 := TURN (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0) 38 Z'
  have hl4 : b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0 = srep [b0, b1, b0, b1] 1 const0 := rfl
  rw [show 5 + 38 = 43 by omega] at h4
  conv at h4 => arg 3; rw [hl4]
  have h5 := BWS 1 const0 (srep [b1] 43 (b0 ▸ₛ b0 ▸ₛ Z'))
  have h6 := FINB (srep [b1, b1, b0, b0] 1 (srep [b1] 43 (b0 ▸ₛ b0 ▸ₛ Z')))
  have h43 : srep [b1] 43 (b0 ▸ₛ b0 ▸ₛ Z') = srep [b1] (2 * 21) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ Z') := by
    rw [show (43 : Nat) = 2 * 21 + 1 by omega, srep_succ_right]
    simp only [sapp_cons, sapp_nil]
  conv at h6 => arg 3; rw [h43]
  have h6_gen : ∀ T : Side,
      cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] 1 T) =
      cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 2 (b0 ▸ₛ b0 ▸ₛ T)) := fun _ => rfl
  conv at h6 => arg 3; rw [h6_gen]
  have h7 := D_gen_iter 21 2 (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ Z')
  obtain ⟨U0, hU0⟩ := iter_D_even 21 1
  rw [show 2 * 1 = 2 by omega] at hU0
  rw [hU0] at h7
  exact ⟨U0, h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))⟩

private theorem win_TR_EXIT (R : Side) :
    Reaches P6_G64
      (Ecfg 0 (b1 ▸ₛ b1 ▸ₛ R))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8 (b0 ▸ₛ b0 ▸ₛ R))) := by
  have h := winRun_reaches P6_G64 86
    ⟨Q.C, [b1, b0, b0, b1] ++ List.replicate 6 b0, b1, [b1, b0, b0, b1, b1]⟩
    ⟨Q.E, [b0, b0], b0, [b1, b0, b0] ++ List.replicate 8 b1 ++ [b0, b0]⟩
    rfl const0 R
  have hL1 : ([b1, b0, b0, b1] ++ List.replicate 6 b0) ++ₛ const0 =
             b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0 := by
    rw [sapp_append, ← const0_eq_sapp_replicate 6]; rfl
  have hL2 : [b0, b0] ++ₛ const0 = const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold, ← const0_unfold]
  have hR2 : ([b1, b0, b0] ++ List.replicate 8 b1 ++ [b0, b0]) ++ₛ R =
             b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8 (b0 ▸ₛ b0 ▸ₛ R) := by
    rw [sapp_append, sapp_append, ← srep_singleton_eq_replicate b1 8]; rfl
  rw [hL1, hL2, hR2] at h
  exact h

/-- Lemma 3.3 (`m ≥ 1` transition, zero touch on `Z`). -/
theorem L3_trans (U : Nat) (Z : Side) :
    Reaches P6_G64
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * U)
        (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8
        (b0 ▸ₛ b0 ▸ₛ srep [b1] (6 * U + 4) (b0 ▸ₛ b0 ▸ₛ Z)))) := by
  have h1 := MCS (2 * U) 1 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 * (2 * U) + 1 = 6 * U + 1 by omega] at h1
  have h2 := START (6 * U + 1) (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 + (6 * U + 1) = (6 * U + 2) + 2 by omega] at h2
  have h3 := FW const0 (6 * U + 2) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (6 * U + 2) + 1 = (6 * U + 1) + 2 by omega] at h3
  have h4 := TURN_ODD_to_Ecfg 0 (6 * U + 1) Z
  simp only [Nat.mul_zero, srep_zero] at h4
  have hsp : srep [b1] ((6 * U + 1) + 5) (b0 ▸ₛ b0 ▸ₛ Z) =
             b1 ▸ₛ b1 ▸ₛ srep [b1] (6 * U + 4) (b0 ▸ₛ b0 ▸ₛ Z) := by
    rw [show (6 * U + 1) + 5 = 2 + (6 * U + 4) by omega, srep_add]; rfl
  rw [hsp] at h4
  have h5 := win_TR_EXIT (srep [b1] (6 * U + 4) (b0 ▸ₛ b0 ▸ₛ Z))
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private theorem win_FIN_11_HALT (T : Side) :
    Reaches P6_G64
      (cfgL Q.F (b1 ▸ₛ b1 ▸ₛ const0) (b1 ▸ₛ b0 ▸ₛ b1 ▸ₛ T))
      ⟨Q.I, b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0, b1, b0 ▸ₛ b0 ▸ₛ T⟩ := by
  have h := winRun_reaches P6_G64 9
    ⟨Q.F, [b1, b0], b1, [b1, b0, b1]⟩
    ⟨Q.I, [b0, b0, b1], b1, [b0, b0]⟩
    rfl const0 T
  have hL : ([b1, b0] ++ₛ const0) = b1 ▸ₛ const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold]
  rw [hL] at h
  simpa [cfgL, sapp] using h

/-- Lemma 3.4 (`m = 0` unconditional HALT at `I1`, zero touch on `Z`!). -/
theorem L3_halt (U : Nat) (Z : Side) :
    ∃ c, isHalted P6_G64 c ∧
      (∀ M, SideHasOnes Z M → SideHasOnes c.right M) ∧
      Reaches P6_G64
        (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * U)
          (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)))
        c := by
  have h1 := MCS (2 * U) 1 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 * (2 * U) + 1 = 6 * U + 1 by omega] at h1
  have h2 := START (6 * U + 1) (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 + (6 * U + 1) = (6 * U + 2) + 2 by omega] at h2
  have h3 := FW const0 (6 * U + 2) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (6 * U + 2) + 1 = (6 * U + 1) + 2 by omega] at h3
  have h4 := EAT_1 const0 (6 * U + 1) (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (6 * U + 1) + 5 = (6 * U + 4) + 2 by omega] at h4
  have h5 := FW (b1 ▸ₛ const0) (6 * U + 4) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (6 * U + 4) + 1 = (6 * U + 3) + 2 by omega] at h5
  have h6 := TURN_ODD_core (b1 ▸ₛ const0) (6 * U + 3) Z
  have h7 := win_FIN_11_HALT (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] ((6 * U + 3) + 5) (b0 ▸ₛ b0 ▸ₛ Z))
  refine ⟨⟨Q.I, b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0, b1,
           b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] ((6 * U + 3) + 5) (b0 ▸ₛ b0 ▸ₛ Z)⟩,
          rfl, ?_, h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))⟩
  intro M hZ
  have h1s : SideHasOnes (srep [b1] ((6 * U + 3) + 5) (b0 ▸ₛ b0 ▸ₛ Z)) M := by
    rw [srep_singleton_eq_replicate]
    exact (hZ.scons b0 |>.scons b0).sapp _
  exact h1s.scons b0 |>.scons b0 |>.scons b1 |>.scons b0 |>.scons b0

/-- Corollary: `Scfg 0 (b1 ▸ₛ b1 ▸ₛ Z)` halts unconditionally at `I1` without touching `Z`! -/
theorem halt_at_S0 (Z : Side) :
    ∃ c, isHalted P6_G64 c ∧
      (∀ M, SideHasOnes Z M → SideHasOnes c.right M) ∧
      Reaches P6_G64 (Scfg 0 (b1 ▸ₛ b1 ▸ₛ Z)) c := by
  unfold Scfg
  simp only [srep_zero]
  obtain ⟨U0, h1⟩ := B1_E0_21 (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  obtain ⟨c, hhalt, hones, h2⟩ := L3_halt U0 Z
  exact ⟨c, hhalt, hones, h1.trans h2⟩

/-! ### 4. Lemma 4 (`M5_clear`, `M5_to_Ecfg`, `step_down`, `exit_m1`, `exit_m2`) -/

/-- Generalized `M5` clearing over an abstract variable `V : Nat` (so `V0_val` is never unfolded inside `srep`!). -/
private theorem M5_from_V_m1 (V : Nat) (R : Side) :
    ∃ B, 1 + 3 ≤ B ∧
      Reaches P6_G64
        (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8
          (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * V) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))))
        (KcWith (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) (List.replicate 1 0) 0 B) := by
  let tail := b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R
  have h3 := R1ITER tail 4 [V] 0
  have h4 := CH tail V [] (0 + 3 * 4)
  let B := iter V (U 0) (0 + 3 * 4)
  have hB : 1 + 3 ≤ B := by
    have := iter_U_ge 0 V 12
    dsimp [B]; omega
  exact ⟨B, hB, h3.trans h4⟩

private theorem M5_from_V_ge2 (V m'' : Nat) (R : Side) :
    ∃ B, (m'' + 2) + 3 ≤ B ∧
      Reaches P6_G64
        (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8
          (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * V) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ
            srep [b1, b1, b0, b0] m'' (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)))))
        (KcWith (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) (List.replicate (m'' + 2) 0) 0 B) := by
  let tail1 := b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R
  let tail0 := b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R
  have h0 : cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8
      (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * V) (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ
        srep [b1, b1, b0, b0] m'' tail1))) =
      KcWith tail1 (V :: 0 :: List.replicate m'' 1) 4 0 := by
    unfold KcWith
    have ho := rgtWith_ones tail1 m'' []
    simp only [List.append_nil, rgtWith] at ho
    simp only [rgtWith, Nat.mul_zero, srep_zero, ho]
    rw [show (0 : Nat) + 1 = 1 by omega, show 2 * 4 = 8 by omega]
    simp only [srep_succ, srep_zero, sapp_cons, sapp_nil]
  rw [h0]
  have h3 := R1ITER tail1 4 (V :: 0 :: List.replicate m'' 1) 0
  have h4 := CH tail1 V (0 :: List.replicate m'' 1) (0 + 3 * 4)
  let b1v := iter V (U 0) (0 + 3 * 4)
  have hb1 : 12 ≤ b1v := by have := iter_U_ge 0 V 12; dsimp [b1v]; omega
  have h4' : KcWith tail1 (0 :: 0 :: List.replicate m'' 1) 0 b1v =
      KcWith tail1 (List.replicate 2 0 ++ List.replicate m'' 1) 0 b1v := by
    simp
  rw [h4'] at h4
  have hones_pos : ∀ d ∈ List.replicate m'' 1, 1 ≤ d := by
    intro d hd; rw [(List.mem_replicate.mp hd).2]; exact Nat.le_refl 1
  obtain ⟨b2v, hb2, h5⟩ := clear_pos_prefix tail1 (List.replicate m'' 1) hones_pos 2 [] b1v (by omega)
  simp only [List.length_replicate, List.append_nil] at hb2 h5
  have h5' : KcWith tail1 (List.replicate (2 + m'') 0) 0 b2v =
      cfgR Q.E const0 (b0 ▸ₛ srep [b1] (2 * b2v + 1)
        (b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b0] (2 * (m'' + 2)) (b1 ▸ₛ b1 ▸ₛ tail0))) := by
    unfold KcWith
    have hz := rgtWith_zeros tail1 (2 + m'') []
    simp only [List.append_nil, rgtWith] at hz
    rw [hz, show 2 + m'' = m'' + 2 by omega]
    simp only [Nat.mul_zero, srep_zero]
    rfl
  rw [h5'] at h5
  have h6 := R23_gen (m'' + 2) b2v tail0 (by omega)
  have h6' : cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1, b1, b0, b0] (m'' + 2)
        (srep [b1] (2 * (b2v + 3 - (m'' + 2))) (b0 ▸ₛ b0 ▸ₛ tail0))) =
      KcWith tail0 (List.replicate (m'' + 1) 1 ++ [b2v + 3 - (m'' + 2)]) 1 0 := by
    unfold KcWith
    rw [rgtWith_ones]
    simp only [rgtWith, Nat.mul_zero, Nat.zero_add, srep_succ, srep_zero, sapp_cons, sapp_nil]
  rw [h6'] at h6
  let ds_new := List.replicate (m'' + 1) 1 ++ [b2v + 3 - (m'' + 2)]
  have h7 := R1ITER tail0 1 ds_new 0
  have h7' : KcWith tail0 ds_new 0 (0 + 3 * 1) =
      KcWith tail0 (List.replicate 0 0 ++ ds_new) 0 3 := by simp
  rw [h7'] at h7
  have hpos_new : ∀ d ∈ ds_new, 1 ≤ d := by
    intro d hd
    simp only [ds_new, List.mem_append, List.mem_replicate, List.mem_singleton] at hd
    rcases hd with ⟨_, rfl⟩ | rfl <;> omega
  obtain ⟨B_end, hBend, h8⟩ := clear_pos_prefix tail0 ds_new hpos_new 0 [] 3 (by omega)
  have hlen_new : ds_new.length = m'' + 2 := by simp [ds_new]
  rw [hlen_new] at hBend h8
  simp only [Nat.zero_add, List.append_nil] at h8
  exact ⟨B_end, by omega, h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))⟩

/-- `M5` clearing for any `m ≥ 1` and ANY right side `R` (zero touch on `R`!):
    `Scfg m R →* KcWith (1 0^4 R) (List.replicate m 0) 0 B` with `B ≥ m + 3`. -/
theorem M5_clear (m : Nat) (hm : 1 ≤ m) (R : Side) :
    ∃ B, m + 3 ≤ B ∧
      Reaches P6_G64 (Scfg m R)
        (KcWith (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) (List.replicate m 0) 0 B) := by
  cases m with
  | zero => omega
  | succ m' =>
    cases m' with
    | zero =>
      unfold Scfg
      simp only [srep_succ, srep_zero, sapp_cons, sapp_nil]
      obtain ⟨U0, h1⟩ := B1_E0_21 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)
      have h2 := L3_trans U0 (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)
      rw [show 6 * U0 + 4 = 2 * (3 * U0 + 2) by omega] at h2
      obtain ⟨B, hB, h3⟩ := M5_from_V_m1 (3 * U0 + 2) R
      exact ⟨B, hB, h1.trans (h2.trans h3)⟩
    | succ m'' =>
      unfold Scfg
      have hrep : srep [b1, b1, b0, b0] (m'' + 2) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) =
          b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ
            srep [b1, b1, b0, b0] m'' (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) := rfl
      rw [hrep]
      obtain ⟨U0, h1⟩ := B1_E0_21 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ
        srep [b1, b1, b0, b0] m'' (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))
      have h2 := L3_trans U0 (b0 ▸ₛ b0 ▸ₛ
        srep [b1, b1, b0, b0] m'' (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))
      rw [show 6 * U0 + 4 = 2 * (3 * U0 + 2) by omega] at h2
      obtain ⟨B, hB, h3⟩ := M5_from_V_ge2 (3 * U0 + 2) m'' R
      exact ⟨B, hB, h1.trans (h2.trans h3)⟩

/-- From the output of `M5_clear` with `R = 11 ▸ₛ Z`, reach `Ecfg m (1^(2*(B+3-m)) 00 Z)`. -/
theorem M5_to_Ecfg (m B : Nat) (hB : m ≤ B) (Z : Side) :
    Reaches P6_G64
      (KcWith (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z) (List.replicate m 0) 0 B)
      (Ecfg m (srep [b1] (2 * (B + 3 - m)) (b0 ▸ₛ b0 ▸ₛ Z))) := by
  unfold KcWith
  have hz := rgtWith_zeros (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z) m []
  simp only [List.append_nil, rgtWith] at hz
  rw [hz]
  simp only [Nat.mul_zero, srep_zero]
  have h1 := START (2 * B + 1) (b0 ▸ₛ srep [b0] (2 * m) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z))
  have heq1 : 3 + (2 * B + 1) = (2 * m + 1) + ((2 * B + 2 - 2 * m) + 1) := by omega
  have hz3 : b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b0] (2 * m) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z) =
             srep [b0] ((2 * m + 1) + 2) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z) := by
    rw [show (2 * m + 1) + 2 = 3 + 2 * m by omega, srep_add]; rfl
  rw [heq1, hz3] at h1
  have h2 := FWS (2 * m + 1) const0 (2 * B + 2 - 2 * m) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  have heq2 : (2 * B + 2 - 2 * m) + 1 = (2 * B + 1 - 2 * m) + 2 := by omega
  have hl2 : b0 ▸ₛ srep [b0, b1] (2 * m + 1) const0 =
             b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b0, b1] (2 * m) const0 := by
    rw [show 2 * m + 1 = 1 + 2 * m by omega, srep_add]; rfl
  rw [heq2, hl2] at h2
  rw [heq2] at h1
  have h3 := TURN_ODD_to_Ecfg m (2 * B + 1 - 2 * m) Z
  rw [show (2 * B + 1 - 2 * m) + 5 = 2 * (B + 3 - m) by omega] at h3
  exact h1.trans (h2.trans h3)

/-- Lemma 4.2a (`StepDown`): for `m ≥ 3` and ANY `Z : Side`,
    `Scfg m (11 Z) →* Scfg (m - 3) (1^(2 * D_new) 00 Z)` with `D_new ≥ 2`. -/
theorem step_down (m : Nat) (hm : 3 ≤ m) (Z : Side) :
    ∃ D_new, 2 ≤ D_new ∧
      Reaches P6_G64 (Scfg m (b1 ▸ₛ b1 ▸ₛ Z))
        (Scfg (m - 3) (srep [b1] (2 * D_new) (b0 ▸ₛ b0 ▸ₛ Z))) := by
  obtain ⟨B, hB, h1⟩ := M5_clear m (by omega) (b1 ▸ₛ b1 ▸ₛ Z)
  have h2 := M5_to_Ecfg m B (by omega) Z
  have h3 := entry_lemma (m - 3) (srep [b1] (2 * (B + 3 - m)) (b0 ▸ₛ b0 ▸ₛ Z))
  rw [show (m - 3) + 3 = m by omega] at h3
  exact ⟨B + 3 - m, by omega, h1.trans (h2.trans h3)⟩

/-- Finite window for `m = 1` clean-K exit (`EXIT_M1`, 276 = 138 + 138 steps). -/
private theorem win_EXIT_M1 (R : Side) :
    Reaches P6_G64
      (Ecfg 1 (b1 ▸ₛ b1 ▸ₛ R))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 14 (b0 ▸ₛ b0 ▸ₛ R))) := by
  let w0 : WinCfg := ⟨Q.C, [b1, b0, b0, b1, b1, b0, b1] ++ List.replicate 16 b0, b1, [b1, b0, b0, b1, b1]⟩
  let w1 : WinCfg := ⟨Q.F, [b1, b1, b1, b1, b1, b1, b1, b0, b0, b1, b0, b0, b0, b0, b0, b0, b0], b1,
                           [b1, b1, b1, b1, b1, b0, b0, b0, b0, b1, b1]⟩
  let w2 : WinCfg := ⟨Q.E, [b0, b0, b0, b0, b0], b0, [b1, b0, b0, b1, b1, b0, b0] ++ List.replicate 14 b1 ++ [b0, b0]⟩
  have ha := winRun_reaches P6_G64 138 w0 w1 rfl const0 R
  have hb := winRun_reaches P6_G64 138 w1 w2 rfl const0 R
  have h := ha.trans hb
  change Reaches P6_G64
    ⟨Q.C, ([b1, b0, b0, b1, b1, b0, b1] ++ List.replicate 16 b0) ++ₛ const0, b1, [b1, b0, b0, b1, b1] ++ₛ R⟩
    ⟨Q.E, [b0, b0, b0, b0, b0] ++ₛ const0, b0, ([b1, b0, b0, b1, b1, b0, b0] ++ List.replicate 14 b1 ++ [b0, b0]) ++ₛ R⟩ at h
  have hL1 : ([b1, b0, b0, b1, b1, b0, b1] ++ List.replicate 16 b0) ++ₛ const0 =
             b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b1, b0, b1, b0] 1 const0 := by
    rw [sapp_append, ← const0_eq_sapp_replicate 16]
    simp only [srep_succ, srep_zero, sapp_cons, sapp_nil]
    rw [← const0_unfold]
  have hL2 : [b0, b0, b0, b0, b0] ++ₛ const0 = const0 := by
    simp only [sapp_cons, sapp_nil]
    rw [← const0_unfold, ← const0_unfold, ← const0_unfold, ← const0_unfold, ← const0_unfold]
  have hR2 : ([b1, b0, b0, b1, b1, b0, b0] ++ List.replicate 14 b1 ++ [b0, b0]) ++ₛ R =
             b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 14 (b0 ▸ₛ b0 ▸ₛ R) := by
    rw [sapp_append, sapp_append, ← srep_singleton_eq_replicate b1 14]; rfl
  rw [hL1, hL2, hR2] at h
  exact h

/-- Lemma 4.2b (`m = 1` exit to clean `Kc`):
    `Scfg 1 (11 ▸ₛ rgt rest) →* Kc (7 :: D_new :: rest) 1 0` with `D_new ≥ 2`. -/
theorem exit_m1 (rest : List Nat) :
    ∃ D_new, 2 ≤ D_new ∧
      Reaches P6_G64 (Scfg 1 (b1 ▸ₛ b1 ▸ₛ rgt rest)) (Kc (7 :: D_new :: rest) 1 0) := by
  obtain ⟨B, hB, h1⟩ := M5_clear 1 (by omega) (b1 ▸ₛ b1 ▸ₛ rgt rest)
  have h2 := M5_to_Ecfg 1 B (by omega) (rgt rest)
  have hsp : srep [b1] (2 * (B + 3 - 1)) (b0 ▸ₛ b0 ▸ₛ rgt rest) =
             b1 ▸ₛ b1 ▸ₛ srep [b1] (2 * (B + 1)) (b0 ▸ₛ b0 ▸ₛ rgt rest) := by
    rw [show 2 * (B + 3 - 1) = 2 + 2 * (B + 1) by omega, srep_add]; rfl
  rw [hsp] at h2
  have h3 := win_EXIT_M1 (srep [b1] (2 * (B + 1)) (b0 ▸ₛ b0 ▸ₛ rgt rest))
  refine ⟨B + 1, by omega, h1.trans (h2.trans h3)⟩

/-- Finite windows for `m = 2` exit (`EXIT_M2_A` 176 steps, `EXIT_M2_B` 1543 steps, `EXIT_M2_FIN` 14 steps). -/
private theorem win_EXIT_M2_A (R : Side) :
    Reaches P6_G64
      (Ecfg 2 R)
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 13 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R))) := by
  have h := winRun_reaches P6_G64 176
    ⟨Q.C, [b1, b0, b0, b1, b1, b0, b1, b0, b1, b0, b1] ++ List.replicate 12 b0, b1, [b1, b0, b0]⟩
    ⟨Q.E, [b0, b0, b0], b0, [b1, b0, b0] ++ List.replicate 13 b1 ++ [b0, b0, b1, b0, b0, b0, b0]⟩
    rfl const0 R
  have hL1 : ([b1, b0, b0, b1, b1, b0, b1, b0, b1, b0, b1] ++ List.replicate 12 b0) ++ₛ const0 =
             b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ srep [b1, b0, b1, b0] 2 const0 := by
    rw [sapp_append, ← const0_eq_sapp_replicate 12]
    simp only [srep_succ, srep_zero, sapp_cons, sapp_nil]
    rw [← const0_unfold]
  have hL2 : [b0, b0, b0] ++ₛ const0 = const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold, ← const0_unfold, ← const0_unfold]
  have hR2 : ([b1, b0, b0] ++ List.replicate 13 b1 ++ [b0, b0, b1, b0, b0, b0, b0]) ++ₛ R =
             b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 13 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ R) := by
    rw [sapp_append, sapp_append, ← srep_singleton_eq_replicate b1 13]; rfl
  rw [hL1, hL2, hR2] at h
  exact h

/-- `EXIT_M2_B` (1543 steps!) decomposed cleanly in 5 lines of `CoreRules` + `win_TR_EXIT`! -/
private theorem win_EXIT_M2_B (R : Side) :
    Reaches P6_G64
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 13 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ R)))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8 (b0 ▸ₛ b0 ▸ₛ srep [b1] 43 (b0 ▸ₛ b0 ▸ₛ R)))) := by
  have h1 := MCS 13 1 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ R)
  rw [show 3 * 13 + 1 = 40 by omega] at h1
  have h2 := START 40 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ R)
  rw [show 3 + 40 = 41 + 2 by omega] at h2
  have h3 := FW const0 41 (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ R)
  rw [show 41 + 1 = 40 + 2 by omega] at h3
  have h4 := TURN_ODD_to_Ecfg 0 40 R
  simp only [Nat.mul_zero, srep_zero] at h4
  have hsp : srep [b1] (40 + 5) (b0 ▸ₛ b0 ▸ₛ R) = b1 ▸ₛ b1 ▸ₛ srep [b1] 43 (b0 ▸ₛ b0 ▸ₛ R) := by
    rw [show (40 : Nat) + 5 = 2 + 43 by omega, srep_add]
    simp only [srep_succ, srep_zero, sapp_cons, sapp_nil]
  rw [hsp] at h4
  have h5 := win_TR_EXIT (srep [b1] 43 (b0 ▸ₛ b0 ▸ₛ R))
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private theorem win_EXIT_M2_FIN (R : Side) :
    Reaches P6_G64
      (cfgR Q.C (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ const0) (b1 ▸ₛ b1 ▸ₛ R))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ R)) := by
  simpa [cfgR, sapp] using
    winRun_reaches P6_G64 14
      ⟨Q.C, [b1, b0, b0, b1], b1, [b1]⟩
      ⟨Q.E, [], b0, [b1, b1, b1, b0, b0]⟩
      rfl const0 R

/-- Final `m = 2` exit (`L4.2d`, zero touch on `Z`):
    `[E>0] 100 1^(2*W') 00 1 00 1111 Z →* [E>0] 100 1^(18*W' + 26) 00 Z`. -/
theorem L4_2d_exit (W' : Nat) (Z : Side) :
    Reaches P6_G64
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * W')
        (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)))
      (cfgR Q.E const0 (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (18 * W' + 26) (b0 ▸ₛ b0 ▸ₛ Z))) := by
  have h1 := MCS (2 * W') 1 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 * (2 * W') + 1 = 6 * W' + 1 by omega] at h1
  have h2 := START (6 * W' + 1) (b0 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 + (6 * W' + 1) = (6 * W' + 2) + 2 by omega] at h2
  have h3 := FW const0 (6 * W' + 2) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (6 * W' + 2) + 1 = (6 * W' + 1) + 2 by omega] at h3
  have h4 := EAT_1 const0 (6 * W' + 1) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (6 * W' + 1) + 5 = (6 * W' + 4) + 2 by omega] at h4
  have h5 := FW (b1 ▸ₛ const0) (6 * W' + 4) (b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (6 * W' + 4) + 1 = (6 * W' + 3) + 2 by omega] at h5
  have h6' := TURN (b1 ▸ₛ const0) (6 * W' + 3) (b1 ▸ₛ b1 ▸ₛ Z)
  have hsp6 : srep [b1] (5 + (6 * W' + 3)) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z) =
              b1 ▸ₛ b1 ▸ₛ srep [b1] (6 * W' + 6) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z) := by
    rw [show 5 + (6 * W' + 3) = 2 + (6 * W' + 6) by omega, srep_add]; rfl
  rw [hsp6] at h6'
  have hc0 : b1 ▸ₛ const0 = b1 ▸ₛ b0 ▸ₛ const0 := by
    conv => lhs; rw [const0_unfold]
  conv at h6' => arg 3; rw [hc0]
  have h7 := FIN const0 (b1 ▸ₛ srep [b1] (6 * W' + 6) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z))
  have h8 := win_EXIT_M2_FIN (srep [b1] (6 * W' + 6) (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z))
  have h9 := MCS (6 * W' + 6) 3 (b0 ▸ₛ b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 * (6 * W' + 6) + 3 = 18 * W' + 21 by omega] at h9
  have h10 := START (18 * W' + 21) (b0 ▸ₛ b1 ▸ₛ b1 ▸ₛ Z)
  rw [show 3 + (18 * W' + 21) = (18 * W' + 22) + 2 by omega] at h10
  have h11 := FW const0 (18 * W' + 22) (b1 ▸ₛ b1 ▸ₛ Z)
  rw [show (18 * W' + 22) + 1 = (18 * W' + 21) + 2 by omega] at h11
  have h12 := TURN const0 (18 * W' + 21) Z
  rw [show 5 + (18 * W' + 21) = 18 * W' + 26 by omega] at h12
  have h13 := FINB (srep [b1] (18 * W' + 26) (b0 ▸ₛ b0 ▸ₛ Z))
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6'.trans (h7.trans
    (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans h13)))))))))))

/-- Lemma 4.2c+d (`m = 2` exit to clean `Kc`):
    `Scfg 2 (11 ▸ₛ rgt rest) →* Kc (D_new :: rest) a_new 0` with `a_new ≥ 1`, `D_new ≥ 2`. -/
theorem exit_m2 (rest : List Nat) :
    ∃ a_new D_new, 1 ≤ a_new ∧ 2 ≤ D_new ∧
      Reaches P6_G64 (Scfg 2 (b1 ▸ₛ b1 ▸ₛ rgt rest))
        (Kc (D_new :: rest) a_new 0) := by
  obtain ⟨B, hB, h1⟩ := M5_clear 2 (by omega) (b1 ▸ₛ b1 ▸ₛ rgt rest)
  have h2 := M5_to_Ecfg 2 B (by omega) (rgt rest)
  have hsp : srep [b1] (2 * (B + 3 - 2)) (b0 ▸ₛ b0 ▸ₛ rgt rest) =
             b1 ▸ₛ b1 ▸ₛ srep [b1] (2 * B) (b0 ▸ₛ b0 ▸ₛ rgt rest) := by
    rw [show 2 * (B + 3 - 2) = 2 + 2 * B by omega, srep_add]; rfl
  rw [hsp] at h2
  have h3 := win_EXIT_M2_A (b1 ▸ₛ b1 ▸ₛ srep [b1] (2 * B) (b0 ▸ₛ b0 ▸ₛ rgt rest))
  have h4 := win_EXIT_M2_B (srep [b1] (2 * B) (b0 ▸ₛ b0 ▸ₛ rgt rest))
  have h43 : srep [b1] 43 (b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * B) (b0 ▸ₛ b0 ▸ₛ rgt rest)) =
             srep [b1] (2 * 21) (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * B) (b0 ▸ₛ b0 ▸ₛ rgt rest)) := by
    rw [show (43 : Nat) = 2 * 21 + 1 by omega, srep_succ_right]
    simp only [sapp_cons, sapp_nil]
  conv at h4 => arg 3; rw [h43]
  have h5 := D_gen_iter 21 8 (b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] (2 * B) (b0 ▸ₛ b0 ▸ₛ rgt rest))
  obtain ⟨W', hW'⟩ := iter_D_even 21 4
  rw [show 2 * 4 = 8 by omega] at hW'
  rw [hW'] at h5
  have hspB : srep [b1] (2 * B) (b0 ▸ₛ b0 ▸ₛ rgt rest) =
              b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ b1 ▸ₛ srep [b1] (2 * (B - 2)) (b0 ▸ₛ b0 ▸ₛ rgt rest) := by
    rw [show 2 * B = 4 + 2 * (B - 2) by omega, srep_add]
    simp only [srep_succ, srep_zero, sapp_cons, sapp_nil]
  conv at h5 => arg 3; rw [hspB]
  have h6 := L4_2d_exit W' (srep [b1] (2 * (B - 2)) (b0 ▸ₛ b0 ▸ₛ rgt rest))
  rw [show 18 * W' + 26 = 2 * (9 * W' + 13) by omega] at h6
  exact ⟨9 * W' + 13, B - 2, by omega, by omega, h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))⟩

/-! ### 5. Iterated `StepDown` and Complete Round Transitions -/

/-- Iterate `step_down` `t` times on `Scfg (3 * t + rem) (rgt (d_head :: tail_list))`
    where `d_head ≥ 2`. Preserves the shape invariant `d_head' ≥ 2`, all new digits `≥ 1`,
    and increases list length by `t`! -/
theorem step_down_iter (t rem : Nat) (d_head : Nat) (hd : 2 ≤ d_head) (tail_list : List Nat) :
    ∃ d_new ps_add,
      2 ≤ d_new ∧
      ps_add.length = t ∧
      (∀ x ∈ ps_add, 1 ≤ x) ∧
      Reaches P6_G64
        (Scfg (3 * t + rem) (rgt (d_head :: tail_list)))
        (Scfg rem (rgt (d_new :: (ps_add ++ tail_list)))) := by
  induction t generalizing d_head tail_list with
  | zero =>
    refine ⟨d_head, [], hd, rfl, fun _ h => by simp at h, ?_⟩
    simpa using Reaches.refl _
  | succ t ih =>
    have hsplit : rgt (d_head :: tail_list) = b1 ▸ₛ b1 ▸ₛ rgt ((d_head - 1) :: tail_list) := by
      simp only [rgt, rgtWith]
      rw [show 2 * d_head = 2 + 2 * (d_head - 1) by omega, srep_add]; rfl
    rw [hsplit]
    obtain ⟨D1, hD1, h1⟩ := step_down (3 * (t + 1) + rem) (by omega) (rgt ((d_head - 1) :: tail_list))
    rw [show 3 * (t + 1) + rem - 3 = 3 * t + rem by omega] at h1
    have h1' : Scfg (3 * t + rem) (srep [b1] (2 * D1) (b0 ▸ₛ b0 ▸ₛ rgt ((d_head - 1) :: tail_list))) =
               Scfg (3 * t + rem) (rgt (D1 :: (d_head - 1) :: tail_list)) := rfl
    rw [h1'] at h1
    obtain ⟨d_new, ps_add, hd_new, hlen, hpos, h2⟩ := ih D1 hD1 ((d_head - 1) :: tail_list)
    refine ⟨d_new, ps_add ++ [d_head - 1], hd_new, by simp [hlen], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hxa | rfl
      · exact hpos x hxa
      · omega
    · simpa [List.append_assoc] using h1.trans h2

/-- Helper: `rgt (List.replicate N 1) = srep [b1, b1, b0, b0] N (b1 ▸ₛ const0)`. -/
theorem rgt_replicate_ones (N : Nat) :
    rgt (List.replicate N 1) = srep [b1, b1, b0, b0] N (b1 ▸ₛ const0) := by
  have := rgtWith_ones (b1 ▸ₛ const0) N []
  simpa [rgt, rgtWith] using this

/-- **Complete Round Halt (`k % 3 = 0`, `k ≥ 3`, `N ≥ 2`)**:
    Starting from `Ecfg k (srep [1,1,0,0] N (1 ▸ₛ const0))`, `P6_G64` halts unconditionally
    at `I1`, leaving at least `N - 1` ones untouched on the right side! -/
theorem round_halt_mod0 (k N : Nat) (hk : 3 ≤ k) (hmod : k % 3 = 0) (hN : 2 ≤ N) :
    ∃ c, isHalted P6_G64 c ∧
      SideHasOnes c.right (N - 1) ∧
      Reaches P6_G64 (Ecfg k (srep [b1, b1, b0, b0] N (b1 ▸ₛ const0))) c := by
  rw [← rgt_replicate_ones]
  have h1 := entry_lemma (k - 3) (rgt (List.replicate N 1))
  rw [show (k - 3) + 3 = k by omega] at h1
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [List.replicate_succ] at h1 ⊢
  by_cases hk3 : k = 3
  · subst hk3
    simp only [Nat.sub_self] at h1
    have hsp : rgt (1 :: List.replicate N' 1) = b1 ▸ₛ b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ rgt (List.replicate N' 1) := rfl
    rw [hsp] at h1
    obtain ⟨c, hhalt, hones, h2⟩ := halt_at_S0 (b0 ▸ₛ b0 ▸ₛ rgt (List.replicate N' 1))
    have hZ : SideHasOnes (b0 ▸ₛ b0 ▸ₛ rgt (List.replicate N' 1)) N' := by
      rw [rgt_replicate_ones]
      exact (SideHasOnes.srep_1100 N' (b1 ▸ₛ const0)).scons b0 |>.scons b0
    exact ⟨c, hhalt, hones N' hZ, h1.trans h2⟩
  · -- k ≥ 6: first step_down turns leading 1 into 0, then (t - 1) step_downs reach Scfg 0
    have hsp : rgt (1 :: List.replicate N' 1) = b1 ▸ₛ b1 ▸ₛ rgt (0 :: List.replicate N' 1) := rfl
    rw [hsp] at h1
    obtain ⟨D1, hD1, h2⟩ := step_down (k - 3) (by omega) (rgt (0 :: List.replicate N' 1))
    have h2' : Scfg (k - 3 - 3) (srep [b1] (2 * D1) (b0 ▸ₛ b0 ▸ₛ rgt (0 :: List.replicate N' 1))) =
               Scfg (k - 6) (rgt (D1 :: 0 :: List.replicate N' 1)) := by
      rw [show k - 3 - 3 = k - 6 by omega]; rfl
    rw [h2'] at h2
    let t := (k - 6) / 3
    have ht : 3 * t + 0 = k - 6 := by dsimp [t]; omega
    rw [← ht] at h2
    obtain ⟨d_new, ps_add, hd_new, _, _, h3⟩ := step_down_iter t 0 D1 hD1 (0 :: List.replicate N' 1)
    have hsp3 : rgt (d_new :: (ps_add ++ 0 :: List.replicate N' 1)) =
        b1 ▸ₛ b1 ▸ₛ rgt ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1)) := by
      simp only [rgt, rgtWith]
      rw [show 2 * d_new = 2 + 2 * (d_new - 1) by omega, srep_add]; rfl
    rw [hsp3] at h3
    obtain ⟨c, hhalt, hones, h4⟩ := halt_at_S0 (rgt ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1)))
    -- Show SideHasOnes on the tail `rgt ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1))`
    have htail_ones : ∀ (xs : List Nat) (s : Side) (M : Nat),
        SideHasOnes s M → SideHasOnes (rgtWith s xs) M := by
      intro xs s M hs
      induction xs with
      | nil => exact hs
      | cons d ds ih =>
        simp only [rgtWith]
        rw [srep_singleton_eq_replicate]
        exact (ih.scons b0 |>.scons b0).sapp _
    have hZ : SideHasOnes (rgt ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1))) N' := by
      have hconcat : rgt ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1)) =
          rgtWith (rgt (List.replicate N' 1)) ((d_new - 1) :: (ps_add ++ [0])) := by
        have hgen : ∀ (as bs : List Nat), rgt (as ++ bs) = rgtWith (rgt bs) as := by
          intro as bs
          induction as with
          | nil => rfl
          | cons a as ih => simp only [List.cons_append, rgt, rgtWith, ih]
        have hlist : ((d_new - 1) :: (ps_add ++ [0])) ++ List.replicate N' 1 =
            (d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1) := by
          simp [List.append_assoc]
        rw [← hlist]
        exact hgen ((d_new - 1) :: (ps_add ++ [0])) (List.replicate N' 1)
      rw [hconcat]
      apply htail_ones
      rw [rgt_replicate_ones]
      exact SideHasOnes.srep_1100 N' (b1 ▸ₛ const0)
    exact ⟨c, hhalt, hones N' hZ, h1.trans (h2.trans (h3.trans h4))⟩

/-- **Complete Round Transition (`k % 3 = 1`, `k ≥ 4`, `N ≥ 2`)**:
    Produces a clean round list `Kc (ps ++ 0 :: List.replicate (N - 1) 1) 1 0` with
    `ps.length ≥ 1`, all elements of `ps` ≥ 1, and exact new length
    `k' = ps.length + 1 + (N - 1)` satisfying `3 * k' + 2 * k = 3 * (N + k - 1) + 5`! -/
theorem round_step_mod1 (k N : Nat) (hk : 4 ≤ k) (hmod : k % 3 = 1) (hN : 2 ≤ N) :
    ∃ ps : List Nat,
      1 ≤ ps.length ∧
      (∀ d ∈ ps, 1 ≤ d) ∧
      3 * (ps.length + 1 + (N - 1)) + 2 * k = 3 * (N + k - 1) + 5 ∧
      Reaches P6_G64
        (Ecfg k (srep [b1, b1, b0, b0] N (b1 ▸ₛ const0)))
        (Kc (ps ++ 0 :: List.replicate (N - 1) 1) 1 0) := by
  rw [← rgt_replicate_ones]
  have h1 := entry_lemma (k - 3) (rgt (List.replicate N 1))
  rw [show (k - 3) + 3 = k by omega] at h1
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel, List.replicate_succ] at h1 ⊢
  by_cases hk4 : k = 4
  · subst hk4
    simp only [show 4 - 3 = 1 by omega] at h1
    have hsp : rgt (1 :: List.replicate N' 1) = b1 ▸ₛ b1 ▸ₛ rgt (0 :: List.replicate N' 1) := rfl
    rw [hsp] at h1
    obtain ⟨D_new, hD, h2⟩ := exit_m1 (0 :: List.replicate N' 1)
    refine ⟨[7, D_new], by simp, ?_, by simp; omega, h1.trans h2⟩
    intro d hd; simp at hd; rcases hd with rfl | rfl <;> omega
  · -- k ≥ 7: 1st step_down then t more step_downs to Scfg 1, then exit_m1
    have hsp : rgt (1 :: List.replicate N' 1) = b1 ▸ₛ b1 ▸ₛ rgt (0 :: List.replicate N' 1) := rfl
    rw [hsp] at h1
    obtain ⟨D1, hD1, h2⟩ := step_down (k - 3) (by omega) (rgt (0 :: List.replicate N' 1))
    have h2' : Scfg (k - 3 - 3) (srep [b1] (2 * D1) (b0 ▸ₛ b0 ▸ₛ rgt (0 :: List.replicate N' 1))) =
               Scfg (k - 6) (rgt (D1 :: 0 :: List.replicate N' 1)) := by
      rw [show k - 3 - 3 = k - 6 by omega]; rfl
    rw [h2'] at h2
    let t := (k - 7) / 3
    have ht : 3 * t + 1 = k - 6 := by dsimp [t]; omega
    rw [← ht] at h2
    obtain ⟨d_new, ps_add, hd_new, hlen, hpos, h3⟩ := step_down_iter t 1 D1 hD1 (0 :: List.replicate N' 1)
    have hsp3 : rgt (d_new :: (ps_add ++ 0 :: List.replicate N' 1)) =
        b1 ▸ₛ b1 ▸ₛ rgt ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1)) := by
      simp only [rgt, rgtWith]
      rw [show 2 * d_new = 2 + 2 * (d_new - 1) by omega, srep_add]; rfl
    rw [hsp3] at h3
    obtain ⟨D_exit, hDex, h4⟩ := exit_m1 ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1))
    let ps := 7 :: D_exit :: (d_new - 1) :: ps_add
    refine ⟨ps, by simp [ps], ?_, ?_, ?_⟩
    · intro d hd
      simp only [ps, List.mem_cons] at hd
      rcases hd with rfl | rfl | rfl | hmem
      · omega
      · omega
      · omega
      · exact hpos d hmem
    · simp only [ps, List.length_cons, hlen]; omega
    · simpa [ps, List.cons_append] using h1.trans (h2.trans (h3.trans h4))

/-- **Complete Round Transition (`k % 3 = 2`, `k ≥ 5`, `N ≥ 2`)**:
    Produces a clean round list `Kc (ps ++ 0 :: List.replicate (N - 1) 1) a_new 0`
    with `a_new ≥ 1`, `ps.length ≥ 1`, all elements of `ps` ≥ 1, and exact new length
    `k' = ps.length + 1 + (N - 1)` satisfying `3 * k' + 2 * k = 3 * (N + k - 1) + 1`! -/
theorem round_step_mod2 (k N : Nat) (hk : 5 ≤ k) (hmod : k % 3 = 2) (hN : 2 ≤ N) :
    ∃ (a_new : Nat) (ps : List Nat),
      1 ≤ a_new ∧
      1 ≤ ps.length ∧
      (∀ d ∈ ps, 1 ≤ d) ∧
      3 * (ps.length + 1 + (N - 1)) + 2 * k = 3 * (N + k - 1) + 1 ∧
      Reaches P6_G64
        (Ecfg k (srep [b1, b1, b0, b0] N (b1 ▸ₛ const0)))
        (Kc (ps ++ 0 :: List.replicate (N - 1) 1) a_new 0) := by
  rw [← rgt_replicate_ones]
  have h1 := entry_lemma (k - 3) (rgt (List.replicate N 1))
  rw [show (k - 3) + 3 = k by omega] at h1
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel, List.replicate_succ] at h1 ⊢
  by_cases hk5 : k = 5
  · subst hk5
    simp only [show 5 - 3 = 2 by omega] at h1
    have hsp : rgt (1 :: List.replicate N' 1) = b1 ▸ₛ b1 ▸ₛ rgt (0 :: List.replicate N' 1) := rfl
    rw [hsp] at h1
    obtain ⟨a_new, D_new, ha, hD, h2⟩ := exit_m2 (0 :: List.replicate N' 1)
    refine ⟨a_new, [D_new], ha, by simp, ?_, by simp; omega, h1.trans h2⟩
    intro d hd; simp at hd; omega
  · have hsp : rgt (1 :: List.replicate N' 1) = b1 ▸ₛ b1 ▸ₛ rgt (0 :: List.replicate N' 1) := rfl
    rw [hsp] at h1
    obtain ⟨D1, hD1, h2⟩ := step_down (k - 3) (by omega) (rgt (0 :: List.replicate N' 1))
    have h2' : Scfg (k - 3 - 3) (srep [b1] (2 * D1) (b0 ▸ₛ b0 ▸ₛ rgt (0 :: List.replicate N' 1))) =
               Scfg (k - 6) (rgt (D1 :: 0 :: List.replicate N' 1)) := by
      rw [show k - 3 - 3 = k - 6 by omega]; rfl
    rw [h2'] at h2
    let t := (k - 8) / 3
    have ht : 3 * t + 2 = k - 6 := by dsimp [t]; omega
    rw [← ht] at h2
    obtain ⟨d_new, ps_add, hd_new, hlen, hpos, h3⟩ := step_down_iter t 2 D1 hD1 (0 :: List.replicate N' 1)
    have hsp3 : rgt (d_new :: (ps_add ++ 0 :: List.replicate N' 1)) =
        b1 ▸ₛ b1 ▸ₛ rgt ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1)) := by
      simp only [rgt, rgtWith]
      rw [show 2 * d_new = 2 + 2 * (d_new - 1) by omega, srep_add]; rfl
    rw [hsp3] at h3
    obtain ⟨a_new, D_exit, ha, hDex, h4⟩ := exit_m2 ((d_new - 1) :: (ps_add ++ 0 :: List.replicate N' 1))
    let ps := D_exit :: (d_new - 1) :: ps_add
    refine ⟨a_new, ps, ha, by simp [ps], ?_, ?_, ?_⟩
    · intro d hd
      simp only [ps, List.mem_cons] at hd
      rcases hd with rfl | rfl | hmem
      · omega
      · omega
      · exact hpos d hmem
    · simp only [ps, List.length_cons, hlen]; omega
    · simpa [ps, List.cons_append] using h1.trans (h2.trans (h3.trans h4))

end BB9
