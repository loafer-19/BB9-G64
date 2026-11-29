/-
  BB9/Main.lean
  Complete, constructive, axiom-free Lean 4 proof that the 9-state 2-symbol Turing machine
  `P6_G64` halts from the all-zero blank tape (`stdBlank`) and exceeds Graham's number
  `graham 64` (and even `graham (arrow 3 3 3)`) in BOTH:
  - the number of 1s left on the tape at halting (`HasAtLeastOnes c.tape (graham 64 + 1)`), and
  - the number of steps before halting (`graham 64 < steps`).
-/
import BB9.TM
import BB9.Bound
import BB9.Arith3Adic
import BB9.CoreRules
import BB9.GadgetRules

namespace BB9

/-! ### 1. Blank-Tape Startup (535 exact steps via pure kernel `rfl`) -/

/-- Starting from the all-zero blank tape `blankCfg` in state `A`, `P6_G64` reaches
    `Kc [0, 1, 1, 1] 4 0` in exactly 535 = 140 + 140 + 140 + 115 steps. -/
theorem blank_to_K4 :
    Reaches P6_G64 blankCfg (Kc [0, 1, 1, 1] 4 0) := by
  let w0 : WinCfg := ⟨Q.A, List.replicate 20 b0, b0, List.replicate 20 b0⟩
  let w1 : WinCfg := ⟨Q.E, [b1, b1, b1, b1, b1, b1, b1, b1, b1, b0, b0, b1, b0, b0, b0, b0, b0, b0, b0, b0], b0,
                           [b0, b1, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0]⟩
  let w2 : WinCfg := ⟨Q.A, [b0, b0, b1, b0, b1, b0, b1, b0, b1, b1, b0, b0, b0, b0, b0, b0, b0, b0], b1,
                           [b1, b1, b1, b1, b1, b1, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0, b0]⟩
  let w3 : WinCfg := ⟨Q.F, [b1, b0, b1, b0, b1, b0, b1, b0, b1, b0, b1, b1, b0, b0, b0, b0, b0, b0, b0, b0], b0,
                           [b1, b0, b1, b1, b0, b0, b1, b1, b0, b0, b1, b0, b0, b0, b0, b0, b0, b0, b0, b0]⟩
  let w4 : WinCfg := ⟨Q.E, [b0, b0, b0], b0,
      [b1, b0, b0, b1, b1, b1, b1, b1, b1, b1, b1, b0, b0, b0, b0,
       b1, b1, b0, b0, b1, b1, b0, b0, b1, b1, b0, b0, b1] ++ List.replicate 9 b0⟩
  have ha := winRun_reaches P6_G64 140 w0 w1 rfl const0 const0
  have hb := winRun_reaches P6_G64 140 w1 w2 rfl const0 const0
  have hc := winRun_reaches P6_G64 140 w2 w3 rfl const0 const0
  have hd := winRun_reaches P6_G64 115 w3 w4 rfl const0 const0
  have h := ha.trans (hb.trans (hc.trans hd))
  change Reaches P6_G64
    ⟨Q.A, List.replicate 20 b0 ++ₛ const0, b0, List.replicate 20 b0 ++ₛ const0⟩
    ⟨Q.E, [b0, b0, b0] ++ₛ const0, b0,
      ([b1, b0, b0, b1, b1, b1, b1, b1, b1, b1, b1, b0, b0, b0, b0,
        b1, b1, b0, b0, b1, b1, b0, b0, b1, b1, b0, b0, b1] ++ List.replicate 9 b0) ++ₛ const0⟩ at h
  have hL0 : List.replicate 20 b0 ++ₛ const0 = const0 := (const0_eq_sapp_replicate 20).symm
  have hL1 : [b0, b0, b0] ++ₛ const0 = const0 := by
    simp only [sapp_cons, sapp_nil]; rw [← const0_unfold, ← const0_unfold, ← const0_unfold]
  have hR1 : ([b1, b0, b0, b1, b1, b1, b1, b1, b1, b1, b1, b0, b0, b0, b0,
      b1, b1, b0, b0, b1, b1, b0, b0, b1, b1, b0, b0, b1] ++ List.replicate 9 b0) ++ₛ const0 =
      b1 ▸ₛ b0 ▸ₛ b0 ▸ₛ srep [b1] 8 (b0 ▸ₛ b0 ▸ₛ rgt [0, 1, 1, 1]) := by
    rw [sapp_append, ← const0_eq_sapp_replicate 9]; rfl
  rw [hL0, hL1, hR1] at h
  exact h

/-! ### 2. Growth Helpers -/

private theorem arrow_j_3_5_ge_9 (j : Nat) (hj : 1 ≤ j) :
    9 * arrow j 3 3 ≤ arrow j 3 5 := by
  have h4 : 3 * arrow j 3 3 ≤ arrow j 3 4 := arrow_succ3 hj 3
  have h5 : 3 * arrow j 3 4 ≤ arrow j 3 5 := arrow_succ3 hj 4
  omega

private theorem arrow_j_3_5_ge_pow3 (j : Nat) (hj : 2 ≤ j) :
    3 ^ (j + 9) ≤ arrow j 3 5 := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h1 : arrow (j' + 1) 3 5 = arrow j' 3 (arrow (j' + 1) 3 4) := arrow_succ_succ j' 3 4
  have h2 : 3 ^ (arrow (j' + 1) 3 4) ≤ arrow j' 3 (arrow (j' + 1) 3 4) :=
    arrow_3_ge_pow3 (by omega)
  have h3 : (j' + 1) + 9 ≤ arrow (j' + 1) 3 3 := arrow_33 (j' + 1)
  have h4 : arrow (j' + 1) 3 3 ≤ arrow (j' + 1) 3 4 :=
    arrow_mono (a := 3) (k := j' + 1) (by omega) (by omega)
  have h5 : 3 ^ ((j' + 1) + 9) ≤ 3 ^ (arrow (j' + 1) 3 4) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_trans h3 h4)
  rw [h1]
  exact Nat.le_trans h5 h2

theorem graham_mono {m n : Nat} (h : m ≤ n) : graham m ≤ graham n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    have h1 : graham k + 9 ≤ arrow (graham k) 3 3 := arrow_33 (graham k)
    change graham m ≤ arrow (graham k) 3 3
    omega

/-! ### 3. Round 1 Clearing: `M1 > arrow 3 3 3` and Exact `2 * B1 + 9 = 5 * 3 ^ (M1 + 1)` -/

private theorem lin_pow3_succ (k : Nat) : 2 * (k + 2) + 10 ≤ 3 ^ (k + 3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show (k + 1) + 3 = (k + 3) + 1 by omega, Nat.pow_succ]
    omega

private theorem round1_clear_aux (b1v b2v B1 : Nat)
    (hb1 : b1v = U 1 12) (hb2 : b2v = U 2 b1v) (hB1 : B1 = U 3 b2v) :
    ∃ M1,
      arrow 3 3 3 < M1 ∧
      M1 + 10 ≤ B1 ∧
      2 * B1 + 9 = 5 * 3 ^ (M1 + 1) ∧
      Reaches P6_G64 (Kc [0, 1, 1, 1] 4 0)
        (Ecfg 4 (srep [b1, b1, b0, b0] (B1 + 1 - 4) (b1 ▸ₛ const0))) := by
  have h1 := R1ITER (b1 ▸ₛ const0) 4 [0, 1, 1, 1] 0
  rw [show 0 + 3 * 4 = 12 by omega] at h1
  have h2 := CDP (b1 ▸ₛ const0) 1 1 [1, 1] 12 (by omega)
  simp only [iter] at h2
  rw [← hb1] at h2
  have hb1_ge : 13 ≤ b1v := by rw [hb1]; have := U_ge 1 12; omega
  have h3 := CDP (b1 ▸ₛ const0) 2 1 [1] b1v (by omega)
  simp only [iter] at h3
  rw [← hb2] at h3
  have hb2_ge : 5 ≤ b2v := by
    rw [hb2]
    have hlow := U_lower 2 b1v
    have h33 := arrow_33 2
    have hm := arrow_mono (a := 3) (k := 2) (x := 3) (y := b1v + 3 - 2) (by omega) (by omega)
    omega
  have h4 := CDP (b1 ▸ₛ const0) 3 1 [] b2v (by omega)
  simp only [iter, List.append_nil] at h4
  rw [← hB1] at h4
  obtain ⟨M1, _, h3adic⟩ := U_pos_3adic 3 (by omega) b2v (by omega)
  rw [← hB1] at h3adic
  have hB1_a5 : arrow 3 3 5 ≤ B1 := by
    rw [hB1]
    have hlow := U_lower 3 b2v
    have hm := arrow_mono (a := 3) (k := 3) (x := 5) (y := b2v + 3 - 3) (by omega) (by omega)
    exact Nat.le_trans hm hlow
  have hB1_pow : 3 ^ (arrow 3 3 3 + 2) ≤ B1 := by
    have h_a5 : arrow 3 3 5 = arrow 2 3 (arrow 3 3 4) := arrow_succ_succ 2 3 4
    have h_a4 : arrow 3 3 4 = arrow 2 3 (arrow 3 3 3) := arrow_succ_succ 2 3 3
    have ha3_ge : 12 ≤ arrow 3 3 3 := arrow_33 3
    have ha4_ge : arrow 3 3 3 + 2 ≤ arrow 3 3 4 := by
      have hgt := arrow_3x 2 (arrow 3 3 3)
      rw [h_a4]; omega
    have hpow1 : 3 ^ (arrow 3 3 3 + 2) ≤ 3 ^ (arrow 3 3 4) :=
      Nat.pow_le_pow_right (by omega) ha4_ge
    have hpow2 : 3 ^ (arrow 3 3 4) ≤ arrow 2 3 (arrow 3 3 4) := arrow_3_ge_pow3 (by omega)
    rw [← h_a5] at hpow2
    exact Nat.le_trans (Nat.le_trans hpow1 hpow2) hB1_a5
  have hM1_gt : arrow 3 3 3 < M1 := by
    have := exp_ge_of_pow3_le h3adic hB1_pow
    omega
  have hB1_ge : M1 + 10 ≤ B1 := by
    have hM1_ge : 2 ≤ M1 := by have := arrow_3_3_3_gt_64; omega
    have hl := lin_pow3_succ (M1 - 2)
    rw [show M1 - 2 + 2 = M1 by omega, show M1 - 2 + 3 = M1 + 1 by omega] at hl
    omega
  have h5 := R4x 4 B1 (by omega)
  exact ⟨M1, hM1_gt, hB1_ge, h3adic, h1.trans (h2.trans (h3.trans (h4.trans h5)))⟩

theorem round1_clear :
    ∃ B1 M1,
      arrow 3 3 3 < M1 ∧
      M1 + 10 ≤ B1 ∧
      2 * B1 + 9 = 5 * 3 ^ (M1 + 1) ∧
      Reaches P6_G64 (Kc [0, 1, 1, 1] 4 0)
        (Ecfg 4 (srep [b1, b1, b0, b0] (B1 + 1 - 4) (b1 ▸ₛ const0))) := by
  obtain ⟨M1, h1, h2, h3, h4⟩ := round1_clear_aux (U 1 12) (U 2 (U 1 12)) (U 3 (U 2 (U 1 12))) rfl rfl rfl
  exact ⟨U 3 (U 2 (U 1 12)), M1, h1, h2, h3, h4⟩

/-! ### 4. Single-Round Step Wrapper -/

private theorem advance_round (M1 k B : Nat) (hk : 4 ≤ k) (hB : k + 5 ≤ B) (hmod : k % 3 ≠ 0) :
    ∃ k' B' M',
      (k % 3 = 1 → 3 * k' + 2 * k = 3 * B + 5) ∧
      (k % 3 = 2 → 3 * k' + 2 * k = 3 * B + 1) ∧
      arrow (k' - 1) 3 5 ≤ B' ∧
      k' + 5 ≤ B' ∧
      2 * B' + 9 = 5 * 3 ^ (M' + 1) ∧
      (M1 + 5 ≤ k' → (3 : Int) ^ (M1 + 2) ∣ (2 * (B' : Int) + 9)) ∧
      Reaches P6_G64
        (Ecfg k (srep [b1, b1, b0, b0] (B + 1 - k) (b1 ▸ₛ const0)))
        (Ecfg k' (srep [b1, b1, b0, b0] (B' + 1 - k') (b1 ▸ₛ const0))) := by
  have hN : 2 ≤ B + 1 - k := by omega
  have hcase : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hcase with h1 | h2
  · obtain ⟨ps, hps_ne, hpos, hlen_eq, hstep⟩ := round_step_mod1 k (B + 1 - k) hk h1 hN
    let k' := ps.length + 1 + (B + 1 - k - 1)
    have hNk : B + 1 - k + k - 1 = B := by omega
    rw [hNk] at hlen_eq
    obtain ⟨B', M', hlow5, hBk', h3adic, hclr⟩ :=
      clear_round_list ps hps_ne hpos (B + 1 - k - 1) (by omega) 1 (by omega)
    have hr4 := R4x k' B' (by omega)
    refine ⟨k', B', M', fun _ => hlen_eq, fun h => by omega, hlow5, hBk', h3adic, ?_,
      hstep.trans (hclr.trans hr4)⟩
    intro hk'M1
    have hpow : 3 ^ (M1 + 13) ≤ B' := by
      have h1a : 3 ^ ((k' - 1) + 9) ≤ arrow (k' - 1) 3 5 := arrow_j_3_5_ge_pow3 (k' - 1) (by omega)
      have h1b : 3 ^ (M1 + 13) ≤ 3 ^ ((k' - 1) + 9) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.le_trans (Nat.le_trans h1b h1a) hlow5
    have hM' : M1 + 13 ≤ M' + 1 := exp_ge_of_pow3_le h3adic hpow
    have h3int : 2 * (B' : Int) + 9 = 5 * (3 : Int) ^ (M' + 1) := nat_3adic_to_int h3adic
    rw [h3int]
    obtain ⟨c, hc⟩ := pow3_dvd_of_le (a := M1 + 2) (b := M' + 1) (by omega)
    exact ⟨5 * c, by rw [hc]; rw [Int.mul_comm 5, Int.mul_assoc]; rw [Int.mul_comm c 5]⟩
  · have hk5 : 5 ≤ k := by omega
    obtain ⟨a_new, ps, ha_new, hps_ne, hpos, hlen_eq, hstep⟩ := round_step_mod2 k (B + 1 - k) hk5 h2 hN
    let k' := ps.length + 1 + (B + 1 - k - 1)
    have hNk : B + 1 - k + k - 1 = B := by omega
    rw [hNk] at hlen_eq
    obtain ⟨B', M', hlow5, hBk', h3adic, hclr⟩ :=
      clear_round_list ps hps_ne hpos (B + 1 - k - 1) (by omega) a_new ha_new
    have hr4 := R4x k' B' (by omega)
    refine ⟨k', B', M', fun h => by omega, fun _ => hlen_eq, hlow5, hBk', h3adic, ?_,
      hstep.trans (hclr.trans hr4)⟩
    intro hk'M1
    have hpow : 3 ^ (M1 + 13) ≤ B' := by
      have h1a : 3 ^ ((k' - 1) + 9) ≤ arrow (k' - 1) 3 5 := arrow_j_3_5_ge_pow3 (k' - 1) (by omega)
      have h1b : 3 ^ (M1 + 13) ≤ 3 ^ ((k' - 1) + 9) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.le_trans (Nat.le_trans h1b h1a) hlow5
    have hM' : M1 + 13 ≤ M' + 1 := exp_ge_of_pow3_le h3adic hpow
    have h3int : 2 * (B' : Int) + 9 = 5 * (3 : Int) ^ (M' + 1) := nat_3adic_to_int h3adic
    rw [h3int]
    obtain ⟨c, hc⟩ := pow3_dvd_of_le (a := M1 + 2) (b := M' + 1) (by omega)
    exact ⟨5 * c, by rw [hc]; rw [Int.mul_comm 5, Int.mul_assoc]; rw [Int.mul_comm c 5]⟩

private theorem next_k_graham {g k B k' : Nat}
    (hkg : graham g + 2 ≤ k) (hlow : arrow (k - 1) 3 5 ≤ B) (hrel : 3 * B + 1 ≤ 3 * k' + 2 * k) :
    graham (g + 1) + 2 ≤ k' ∧ k + 1 ≤ k' := by
  have hg4 : 4 ≤ graham g := graham_ge_4 g
  have h1 : 9 * arrow (k - 1) 3 3 ≤ B :=
    Nat.le_trans (arrow_j_3_5_ge_9 (k - 1) (by omega)) hlow
  have h2 : (k - 1) + 9 ≤ arrow (k - 1) 3 3 := arrow_33 (k - 1)
  have h3 : graham (g + 1) ≤ arrow (k - 1) 3 3 := by
    change arrow (graham g) 3 3 ≤ arrow (k - 1) 3 3
    exact arrow_level_le (by omega) (by omega)
  have h4 : 4 ≤ graham (g + 1) := graham_ge_4 (g + 1)
  omega

private theorem bound_N_ge {G1 G2 kF BF A : Nat}
    (hkF : 4 ≤ kF) (h9 : 9 * A ≤ BF) (hkA : (kF - 1) + 9 ≤ A) (hkG : G2 + 2 ≤ kF) (hG : G1 ≤ G2) :
    G1 + 1 ≤ BF + 1 - kF - 1 := by
  omega

private theorem lt_of_add_one_le {a b : Nat} (h : a + 1 ≤ b) : a < b := by
  omega

private theorem round1_arith {M1 B1 k2 : Nat}
    (hB1_int : 2 * (B1 : Int) + 9 = 5 * (3 : Int) ^ (M1 + 1))
    (hk2_rel : 3 * k2 + 2 * 4 = 3 * B1 + 5) :
    2 * (k2 : Int) + 5 = 5 * (3 : Int) ^ (M1 + 1) - 6 ∧ k2 % 3 = 2 := by
  have hq2 : 2 * (k2 : Int) + 5 = 5 * (3 : Int) ^ (M1 + 1) - 6 := by omega
  have hpow := pow3_succ_int M1
  exact ⟨hq2, by omega⟩

private theorem round2_arith {M1 k2 B2 k3 : Nat} {d2 : Int} (hM1 : 2 ≤ M1)
    (hq2 : 2 * (k2 : Int) + 5 = 5 * (3 : Int) ^ (M1 + 1) - 6)
    (hd2 : 2 * (B2 : Int) + 9 = (3 : Int) ^ (M1 + 2) * d2)
    (hk3_rel : 3 * k3 + 2 * k2 = 3 * B2 + 1) :
    2 * (k3 : Int) + 5 = (3 : Int) ^ (M1 + 2) * d2 - 10 * (3 : Int) ^ M1 + 4 ∧ k3 % 3 = 1 := by
  have hq3 : 2 * (k3 : Int) + 5 = (3 : Int) ^ (M1 + 2) * d2 - 10 * (3 : Int) ^ M1 + 4 := by
    have hstep : 3 * (2 * (k3 : Int) + 5) = 3 * (2 * (B2 : Int) + 9) - 2 * (2 * (k2 : Int) + 5) := by omega
    rw [hd2, hq2, pow3_succ_int M1] at hstep
    omega
  have hk3_mod : k3 % 3 = 1 := by
    obtain ⟨u1, hu1⟩ := pow3_dvd_of_le (a := 1) (b := M1) (by omega)
    obtain ⟨u2, hu2⟩ := pow3_dvd_of_le (a := 1) (b := M1 + 2) (by omega)
    rw [int_pow_one] at hu1 hu2
    have hq3' := hq3
    rw [hu1, hu2, Int.mul_assoc 3 u2 d2] at hq3'
    omega
  exact ⟨hq3, hk3_mod⟩

private theorem round3_arith {M1 k3 B3 k4 : Nat} {d2 d3 : Int} (hM1 : 2 ≤ M1)
    (hq3 : 2 * (k3 : Int) + 5 = (3 : Int) ^ (M1 + 2) * d2 - 10 * (3 : Int) ^ M1 + 4)
    (hd3 : 2 * (B3 : Int) + 9 = (3 : Int) ^ (M1 + 2) * d3)
    (hk4_rel : 3 * k4 + 2 * k3 = 3 * B3 + 5) :
    (3 : Int) ^ (M1 + 1) ∣ ((2 * (k4 : Int) + 5) - 20 * (3 : Int) ^ (M1 - 1)) := by
  have hstep : 3 * (2 * (k4 : Int) + 5) = 3 * (2 * (B3 : Int) + 9) - 2 * (2 * (k3 : Int) + 5) + 8 := by omega
  rw [hd3, hq3] at hstep
  exact round3_to_round4_3adic hM1 hstep

private theorem loop_mod2_arith {M1 j kj : Nat} (hj : j + 1 ≤ M1 - 1)
    (hinvj : (3 : Int) ^ (M1 + 1 - j) ∣
      ((2 * (kj : Int) + 5) - (-2 : Int) ^ j * 20 * (3 : Int) ^ (M1 - 1 - j))) :
    kj % 3 = 2 := by
  obtain ⟨c, hc⟩ := hinvj
  obtain ⟨u1, hu1⟩ := pow3_dvd_of_le (a := 1) (b := M1 + 1 - j) (by omega)
  obtain ⟨u2, hu2⟩ := pow3_dvd_of_le (a := 1) (b := M1 - 1 - j) (by omega)
  rw [int_pow_one] at hu1 hu2
  rw [hu1, hu2] at hc
  have hmul1 : (-2 : Int) ^ j * 20 * (3 * u2) = 3 * ((-2 : Int) ^ j * 20 * u2) := by
    rw [← Int.mul_assoc, Int.mul_comm ((-2 : Int) ^ j * 20) 3, Int.mul_assoc]
  have hmul2 : 3 * u1 * c = 3 * (u1 * c) := Int.mul_assoc 3 u1 c
  rw [hmul1, hmul2] at hc
  omega

private theorem loop_final_mod0_arith {M1 kF : Nat} (hM1 : 2 ≤ M1)
    (hinvF : (3 : Int) ^ (M1 + 1 - (M1 - 1)) ∣
      ((2 * (kF : Int) + 5) - (-2 : Int) ^ (M1 - 1) * 20 * (3 : Int) ^ (M1 - 1 - (M1 - 1)))) :
    kF % 3 = 0 := by
  rw [show M1 - 1 - (M1 - 1) = 0 by omega,
      show M1 + 1 - (M1 - 1) = 2 by omega] at hinvF
  simp only [Int.pow_zero, Int.mul_one] at hinvF
  obtain ⟨c, hc⟩ := hinvF
  obtain ⟨m, hm⟩ := neg2_pow_mod3 (M1 - 1)
  have hpow2 : (3 : Int) ^ 2 = 9 := by decide
  rw [hpow2] at hc
  have hneg : (-2 : Int) ^ (M1 - 1) = 3 * m + 1 := by omega
  rw [hneg] at hc
  omega

/-! ### 5. Full `M1 + 3`-Round Execution, Unconditional Halting, and Graham Lower Bounds -/

/-- Parameterized over abstract `G : Nat → Nat` and `T : Nat` so `omega` / `whnf` never
    attempts to evaluate closed terms like `graham 1`, `graham 2`, or `arrow 3 3 3`! -/
private theorem P6_G64_stream_halts_from_round1
    (G : Nat → Nat)
    (hG0 : G 0 = 4)
    (hG_step : ∀ {g k B k'}, G g + 2 ≤ k → arrow (k - 1) 3 5 ≤ B →
      3 * B + 1 ≤ 3 * k' + 2 * k → G (g + 1) + 2 ≤ k' ∧ k + 1 ≤ k')
    (hG_mono : ∀ {m n}, m ≤ n → G m ≤ G n)
    (T B1 M1 : Nat)
    (hT64 : 64 < T)
    (hM1_gt : T < M1)
    (hB1_ge : M1 + 10 ≤ B1)
    (hB1_3adic : 2 * B1 + 9 = 5 * 3 ^ (M1 + 1))
    (hr1 : Reaches P6_G64 (Kc [0, 1, 1, 1] 4 0)
      (Ecfg 4 (srep [b1, b1, b0, b0] (B1 + 1 - 4) (b1 ▸ₛ const0)))) :
    ∃ c, isHalted P6_G64 c ∧
      SideHasOnes c.right (G T + 1) ∧
      Reaches P6_G64 blankCfg c := by
  have hstart := blank_to_K4
  have hM1_ge2 : 2 ≤ M1 := by omega
  have hB1_int : 2 * (B1 : Int) + 9 = 5 * (3 : Int) ^ (M1 + 1) := nat_3adic_to_int hB1_3adic
  have hreach1 : Reaches P6_G64 blankCfg
      (Ecfg 4 (srep [b1, b1, b0, b0] (B1 + 1 - 4) (b1 ▸ₛ const0))) := hstart.trans hr1

  -- Round 1 → Round 2 (`k1 = 4`, `k1 % 3 = 1`)
  obtain ⟨k2, B2, M2, hrel1, _, hlow2, hBk2, _, hB2_dvd, h12⟩ :=
    advance_round M1 4 B1 (by omega) (by omega) (by omega)
  have hk2_rel : 3 * k2 + 2 * 4 = 3 * B1 + 5 := hrel1 rfl
  have hk2_M1 : M1 + 5 ≤ k2 := by omega
  have hk2_g0 : G 0 + 2 ≤ k2 := by omega
  obtain ⟨hq2, hk2_mod⟩ := round1_arith hB1_int hk2_rel
  have hB2_div : (3 : Int) ^ (M1 + 2) ∣ (2 * (B2 : Int) + 9) := hB2_dvd hk2_M1
  clear hB1_3adic hB1_int hrel1 hk2_rel hB2_dvd

  -- Round 2 → Round 3 (`k2 % 3 = 2`)
  obtain ⟨k3, B3, M3, _, hrel2, hlow3, hBk3, _, hB3_dvd, h23⟩ :=
    advance_round M1 k2 B2 (by omega) hBk2 (by omega)
  have hk3_rel : 3 * k3 + 2 * k2 = 3 * B2 + 1 := hrel2 hk2_mod
  have ⟨hk3_g1, hk3_gt⟩ := hG_step (k' := k3) hk2_g0 hlow2 (Nat.le_of_eq hk3_rel.symm)
  have hk3_M1 : M1 + 5 ≤ k3 := by omega
  have hB3_div : (3 : Int) ^ (M1 + 2) ∣ (2 * (B3 : Int) + 9) := hB3_dvd hk3_M1
  obtain ⟨d2, hd2⟩ := hB2_div
  obtain ⟨hq3, hk3_mod⟩ := round2_arith hM1_ge2 hq2 hd2 hk3_rel
  clear hq2 hk2_mod hd2 hrel2 hlow2 hBk2 hk2_g0 hk2_M1 hk3_rel hB3_dvd

  -- Round 3 → Round 4 (`k3 % 3 = 1`)
  obtain ⟨k4, B4, M4, hrel3, _, hlow4, hBk4, _, hB4_dvd, h34⟩ :=
    advance_round M1 k3 B3 (by omega) hBk3 (by omega)
  have hk4_rel : 3 * k4 + 2 * k3 = 3 * B3 + 5 := hrel3 hk3_mod
  have hk4_ge : 3 * B3 + 1 ≤ 3 * k4 + 2 * k3 := by omega
  have ⟨hk4_g2, hk4_gt⟩ := hG_step (k' := k4) hk3_g1 hlow3 hk4_ge
  have hk4_M1 : M1 + 5 ≤ k4 := by omega
  have hB4_div : (3 : Int) ^ (M1 + 2) ∣ (2 * (B4 : Int) + 9) := hB4_dvd hk4_M1
  obtain ⟨d3, hd3⟩ := hB3_div
  have hq4_inv := round3_arith hM1_ge2 hq3 hd3 hk4_rel
  clear hq3 hk3_mod hd3 hrel3 hlow3 hBk3 hk3_g1 hk3_M1 hk4_rel hk4_ge hB4_dvd

  -- Main constructive induction from Round 4 to Round 4 + j (for all j ≤ M1 - 1)
  have hloop : ∀ j, j ≤ M1 - 1 →
      ∃ k B,
        Reaches P6_G64 blankCfg (Ecfg k (srep [b1, b1, b0, b0] (B + 1 - k) (b1 ▸ₛ const0))) ∧
        k + 5 ≤ B ∧
        M1 + 5 ≤ k ∧
        G (2 + j) + 2 ≤ k ∧
        arrow (k - 1) 3 5 ≤ B ∧
        (3 : Int) ^ (M1 + 2) ∣ (2 * (B : Int) + 9) ∧
        (3 : Int) ^ (M1 + 1 - j) ∣
          ((2 * (k : Int) + 5) - (-2 : Int) ^ j * 20 * (3 : Int) ^ (M1 - 1 - j)) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨k4, B4, hreach1.trans (h12.trans (h23.trans h34)), hBk4, hk4_M1, hk4_g2, hlow4, hB4_div, ?_⟩
      simpa using hq4_inv
    | succ j ih =>
      obtain ⟨kj, Bj, hreachj, hBkj, hkj_M1, hkj_g, hlowj, hBj_div, hinvj⟩ := ih (by omega)
      have hkj_mod : kj % 3 = 2 := loop_mod2_arith hj hinvj
      obtain ⟨kj', Bj', Mj', _, hrelj, hlowj', hBkj', _, hBj'_dvd, hstepj⟩ :=
        advance_round M1 kj Bj (by omega) hBkj (by omega)
      have hkj'_rel : 3 * kj' + 2 * kj = 3 * Bj + 1 := hrelj hkj_mod
      have ⟨hkj'_g, hkj'_gt⟩ := hG_step (k' := kj') hkj_g hlowj (Nat.le_of_eq hkj'_rel.symm)
      have hkj'_M1 : M1 + 5 ≤ kj' := by omega
      have hBj'_div : (3 : Int) ^ (M1 + 2) ∣ (2 * (Bj' : Int) + 9) := hBj'_dvd hkj'_M1
      have hst : 3 * (2 * (kj' : Int) + 5) = 3 * (2 * (Bj : Int) + 9) - 2 * (2 * (kj : Int) + 5) := by
        clear hinvj hBj_div hBj'_div hG_step hG_mono hG0 hT64 hM1_gt hB1_ge hq4_inv hB4_div
        omega
      have hinv_next := step_j_3adic hj hinvj hBj_div hst
      refine ⟨kj', Bj', hreachj.trans hstepj, hBkj', hkj'_M1, ?_, hlowj', hBj'_div, hinv_next⟩
      rw [show 2 + (j + 1) = (2 + j) + 1 by omega]
      exact hkj'_g

  -- Evaluate at j = M1 - 1 (Round M1 + 3): k % 3 = 0 -> UNCONDITIONAL HALT AT I1!
  obtain ⟨kF, BF, hreachF, hBkF, hkF_M1, hkF_g, hlowF, _, hinvF⟩ := hloop (M1 - 1) (Nat.le_refl _)
  have hkF_mod0 : kF % 3 = 0 := loop_final_mod0_arith hM1_ge2 hinvF
  obtain ⟨c_halt, hhalt, hones, hfin⟩ :=
    round_halt_mod0 kF (BF + 1 - kF) (by omega) hkF_mod0 (by omega)
  have hN_ge : G T + 1 ≤ BF + 1 - kF - 1 := by
    have h9 : 9 * arrow (kF - 1) 3 3 ≤ BF :=
      Nat.le_trans (arrow_j_3_5_ge_9 (kF - 1) (by omega)) hlowF
    have hk_le : (kF - 1) + 9 ≤ arrow (kF - 1) 3 3 := arrow_33 (kF - 1)
    have hidx : T ≤ 2 + (M1 - 1) := by omega
    have hg_le : G T ≤ G (2 + (M1 - 1)) := hG_mono hidx
    exact bound_N_ge (by omega) h9 hk_le hkF_g hg_le
  exact ⟨c_halt, hhalt, hones.mono hN_ge, hreachF.trans hfin⟩

theorem P6_G64_stream_halts_exceeding_G_pent3 :
    ∃ c, isHalted P6_G64 c ∧
      SideHasOnes c.right (graham (arrow 3 3 3) + 1) ∧
      Reaches P6_G64 blankCfg c := by
  obtain ⟨B1, M1, hM1_gt, hB1_ge, hB1_3adic, hr1⟩ := round1_clear
  exact P6_G64_stream_halts_from_round1 graham rfl
    (fun h1 h2 h3 => next_k_graham h1 h2 h3) (fun h => graham_mono h)
    (arrow 3 3 3) B1 M1 arrow_3_3_3_gt_64 hM1_gt hB1_ge hB1_3adic hr1

/-! ### 6. Final Textbook `Int → Bool` Main Theorems (`Σ(9) > G_64` and `S(9) > G_64`) -/

/-- **Main Theorem (Ultra-Strong Form)**:
    Starting from the all-zero blank `Int → Bool` tape (`stdBlank`), the 9-state 2-symbol
    Turing machine `P6_G64` halts after `steps` steps at configuration `c`, with BOTH:
    - `graham (arrow 3 3 3) < steps`, and
    - at least `graham (arrow 3 3 3) + 1` ones on the tape (`HasAtLeastOnes c.tape (graham (arrow 3 3 3) + 1)`). -/
theorem P6_G64_halts_exceeding_G_pent3 :
    ∃ steps c,
      StdSteps P6_G64 steps stdBlank c ∧
      stdHalted P6_G64 c ∧
      HasAtLeastOnes c.tape (graham (arrow 3 3 3) + 1) ∧
      graham (arrow 3 3 3) < steps := by
  obtain ⟨c_stream, hhalt, hones, ⟨steps, hsteps⟩⟩ := P6_G64_stream_halts_exceeding_G_pent3
  obtain ⟨h_end, hstd_steps⟩ := steps_toStd P6_G64 steps 0 blankCfg c_stream hsteps
  rw [toStd_blank] at hstd_steps
  have hstd_halt : stdHalted P6_G64 (toStd h_end c_stream) := halted_toStd P6_G64 h_end c_stream hhalt
  have hstd_ones : HasAtLeastOnes (toStd h_end c_stream).tape (graham (arrow 3 3 3) + 1) :=
    hones.toStdRight h_end c_stream
  have hsteps_ge : graham (arrow 3 3 3) + 1 ≤ steps :=
    stdSteps_ge_of_hasAtLeastOnes P6_G64 steps (graham (arrow 3 3 3) + 1) _ hstd_steps hstd_ones
  exact ⟨steps, toStd h_end c_stream, hstd_steps, hstd_halt, hstd_ones, lt_of_add_one_le hsteps_ge⟩

/-- **Headline Theorem (`BB(9) > G_64` and `Σ(9) > G_64`)**:
    The 9-state 2-symbol Turing machine `P6_G64` (`1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH---`)
    halts from the blank tape with strictly more than Graham's number `G_64 = graham 64`
    ones on the tape AND strictly more than `G_64` halting steps! -/
theorem P6_G64_beats_G64 :
    ∃ steps c,
      StdSteps P6_G64 steps stdBlank c ∧
      stdHalted P6_G64 c ∧
      HasAtLeastOnes c.tape (graham 64 + 1) ∧
      graham 64 < steps := by
  obtain ⟨steps, c, hsteps, hhalt, hones, hgt⟩ := P6_G64_halts_exceeding_G_pent3
  have hg : graham 64 ≤ graham (arrow 3 3 3) := graham_mono (Nat.le_of_succ_le arrow_3_3_3_gt_64)
  obtain ⟨L, hnd, hlen, hall⟩ := hones
  exact ⟨steps, c, hsteps, hhalt, ⟨L, hnd, Nat.le_trans (Nat.add_le_add_right hg 1) hlen, hall⟩,
    Nat.lt_of_le_of_lt hg hgt⟩

end BB9
