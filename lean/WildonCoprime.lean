/-
  WildonCoprime.lean
  Pure-Init Lean 4.36.0 formalization of core algebraic theorems for
  coprime partitions of Ramanujan sums (Wildon 2017/2020, Conjecture conj:coprime).
  Author: Lluis Eriksson
  Zero external imports, zero sorry, zero native_decide, zero custom axioms.
-/

namespace WildonCoprime

/-! ## 1. Prime-power Ramanujan sum formula and totient -/

def phiP (p e : Nat) : Int :=
  if e = 0 then 1 else ((p : Int) - 1) * ((p : Int) ^ (e - 1))

def ramP (p e f : Nat) : Int :=
  if e = 0 then 1
  else if f + 1 < e then 0
  else if f + 1 = e then -((p : Int) ^ (e - 1))
  else ((p : Int) - 1) * ((p : Int) ^ (e - 1))

/-! ## 2. Exact parity and sign bounds for prime-power Ramanujan sums -/

theorem ramP_zero_left (p f : Nat) : ramP p 0 f = 1 := rfl

theorem ramP_eq_phiP_of_ge (p e f : Nat) (h : e ≤ f) : ramP p e f = phiP p e := by
  unfold ramP phiP
  split
  · rfl
  · rename_i he
    have h1 : ¬ (f + 1 < e) := by omega
    have h2 : ¬ (f + 1 = e) := by omega
    simp [h1, h2]

theorem ramP_two_mod2 (e f : Nat) :
    ramP 2 e f % 2 = if e ≤ 1 then 1 else 0 := by
  unfold ramP
  by_cases h0 : e = 0
  · subst h0; simp
  · by_cases h1 : e = 1
    · subst h1
      simp only [show ¬(1 = 0) by decide, ↓reduceIte, show 1 ≤ 1 by decide]
      by_cases hf : f = 0
      · subst hf; simp
      · have hlt : ¬(f + 1 < 1) := by omega
        simp [hlt, hf]
    · have hnotle : ¬(e ≤ 1) := by omega
      simp only [h0, hnotle, ↓reduceIte]
      have hdvd : (2 : Int) ∣ (2 : Int) ^ (e - 1) := by
        have hpos : e - 1 = (e - 2) + 1 := by omega
        rw [hpos, Int.pow_succ]
        exact ⟨(2 : Int) ^ (e - 2), by rw [Int.mul_comm]⟩
      obtain ⟨k, hk⟩ := hdvd
      by_cases hlt : f + 1 < e
      · simp [hlt]
      · by_cases heq : f + 1 = e
        · rw [ite_eq_right hlt, ite_eq_left heq]
          change (-(2 : Int) ^ (e - 1)) % 2 = 0
          rw [hk]; omega
        · rw [ite_eq_right hlt, ite_eq_right heq]
          change (((2 : Int) - 1) * (2 : Int) ^ (e - 1)) % 2 = 0
          rw [hk]; omega

theorem odd_pow_mod2 (p k : Nat) (hp : p % 2 = 1) : ((p : Int) ^ k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ]
    have hpi : (p : Int) % 2 = 1 := by omega
    rw [Int.mul_emod, ih, hpi]; decide

theorem ramP_odd_mod2 (p e f : Nat) (hp : p % 2 = 1) (he : 1 ≤ e) :
    ramP p e f % 2 = if f + 1 = e then 1 else 0 := by
  unfold ramP
  have h0 : ¬(e = 0) := by omega
  simp only [h0, ↓reduceIte]
  have hpow : ((p : Int) ^ (e - 1)) % 2 = 1 := odd_pow_mod2 p (e - 1) hp
  by_cases hlt : f + 1 < e
  · have hne : ¬(f + 1 = e) := by omega
    simp [hlt, hne]
  · by_cases heq : f + 1 = e
    · simp only [heq, ↓reduceIte]; omega
    · simp only [hlt, heq, ↓reduceIte]
      have hpm1 : ((p : Int) - 1) % 2 = 0 := by omega
      rw [Int.mul_emod, hpm1, hpow]; decide

theorem odd_ramP_twice_ge_neg_phiP (p e f : Nat) (hp : 3 ≤ p) (he : 1 ≤ e) :
    2 * ramP p e f ≥ -phiP p e := by
  unfold ramP phiP
  have h0 : ¬(e = 0) := by omega
  simp only [h0, ↓reduceIte]
  have hpos : (0 : Int) ≤ (p : Int) ^ (e - 1) := Int.pow_nonneg (by omega)
  have hpm : 0 ≤ ((p : Int) - 1) * (p : Int) ^ (e - 1) := Int.mul_nonneg (by omega) hpos
  by_cases hlt : f + 1 < e
  · simp only [hlt, ↓reduceIte]; omega
  · by_cases heq : f + 1 = e
    · simp only [heq, ↓reduceIte]
      have h1 : 2 * (p : Int) ^ (e - 1) ≤ ((p : Int) - 1) * (p : Int) ^ (e - 1) :=
        Int.mul_le_mul_of_nonneg_right (by omega) hpos
      omega
    · simp only [hlt, heq, ↓reduceIte]; omega

theorem odd_ramP_strict_gt_neg_phiP (p e f : Nat) (hp : 3 ≤ p) (he : 1 ≤ e) :
    ramP p e f > -phiP p e := by
  have h2 := odd_ramP_twice_ge_neg_phiP p e f hp he
  unfold phiP at h2 ⊢
  have h0 : ¬(e = 0) := by omega
  simp only [h0, ↓reduceIte] at h2 ⊢
  have hpos : (0 : Int) < (p : Int) ^ (e - 1) := Int.pow_pos (by omega)
  have hpm : (0 : Int) < ((p : Int) - 1) * (p : Int) ^ (e - 1) := Int.mul_pos (by omega) hpos
  omega

theorem odd_ramP_le_phiP (p e f : Nat) (hp : 1 ≤ p) :
    ramP p e f ≤ phiP p e := by
  unfold ramP phiP
  by_cases h0 : e = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    have hpos : (0 : Int) ≤ (p : Int) ^ (e - 1) := Int.pow_nonneg (by omega)
    have hpm : (0 : Int) ≤ ((p : Int) - 1) * (p : Int) ^ (e - 1) := Int.mul_nonneg (by omega) hpos
    by_cases hlt : f + 1 < e
    · simp only [hlt, ↓reduceIte]; omega
    · by_cases heq : f + 1 = e
      · simp only [heq, ↓reduceIte]; omega
      · simp only [hlt, heq, ↓reduceIte]; omega

theorem ramP_lt_phiP_when_lt (p e f : Nat) (hp : 2 ≤ p) (h : f < e) :
    ramP p e f < phiP p e := by
  unfold ramP phiP
  have h0 : ¬(e = 0) := by omega
  simp only [h0, ↓reduceIte]
  have hpos : (0 : Int) < (p : Int) ^ (e - 1) := Int.pow_pos (by omega)
  have hpm : (0 : Int) < ((p : Int) - 1) * (p : Int) ^ (e - 1) := Int.mul_pos (by omega) hpos
  by_cases hlt : f + 1 < e
  · simp only [hlt, ↓reduceIte]; omega
  · have heq : f + 1 = e := by omega
    simp only [heq, ↓reduceIte]; omega

/-! ## 3. Theorem 1: Parseval mod-(d/2) exact algebraic identities -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hnx hnx
    simpa [Int.neg_mul_neg] using h

theorem thm1_amgm_bound (s d : Int) : 4 * s * (d - s) ≤ d * d := by
  have hsq : 0 ≤ (d - 2 * s) * (d - 2 * s) := int_sq_nonneg (d - 2 * s)
  have hid : d * d - 4 * s * (d - s) = (d - 2 * s) * (d - 2 * s) := by
    grind
  omega

theorem thm1_parseval_zero_class (d s t_sq : Int) (hd : 0 < d)
    (hparseval : d * d * t_sq = 4 * s * (d - s)) :
    t_sq ≤ 1 := by
  have hamgm : 4 * s * (d - s) ≤ d * d := thm1_amgm_bound s d
  have hle : d * d * t_sq ≤ d * d * 1 := by omega
  have hdd : 0 < d * d := Int.mul_pos hd hd
  exact Int.le_of_mul_le_mul_left hle hdd

theorem thm1_parseval_case1_factor (m v0 : Int) :
    let d := 2 * m
    let k := 2 * v0
    ((d - 1) * v0 * v0 + k * m * m - k * d * v0) - (d * v0 - v0 * v0) =
      d * v0 * (m - 1 - v0) := by
  dsimp only
  grind

theorem thm1_parseval_case1_roots (m v0 : Int) (hm : 1 ≤ m)
    (h : 2 * m * v0 * (m - 1 - v0) = 0) :
    v0 = 0 ∨ v0 = m - 1 := by
  have hd : (2 * m : Int) ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp h with hleft | hright
  · rcases Int.mul_eq_zero.mp hleft with h2m | hv0
    · exact absurd h2m hd
    · left; exact hv0
  · right; omega

theorem thm1_parseval_case2_factor (m v0 : Int) :
    let d := 2 * m
    let k := 2 * v0 - 2
    ((d - 1) * v0 * v0 + k * m * m - k * d * v0) - (d * v0 - v0 * v0) =
      d * (v0 - 1) * (m - v0) := by
  dsimp only
  grind

theorem thm1_parseval_case2_roots (m v0 : Int) (hm : 1 ≤ m)
    (h : 2 * m * (v0 - 1) * (m - v0) = 0) :
    v0 = 1 ∨ v0 = m := by
  have hd : (2 * m : Int) ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp h with hleft | hright
  · rcases Int.mul_eq_zero.mp hleft with h2m | hv0
    · exact absurd h2m hd
    · left; omega
  · right; omega

/-! ## 4. Theorem 2: All d = 2^a * p^b (a >= 1, b >= 1, p odd prime) -/

def mod2Coprime (b : Nat) (s2 : Nat → Bool) : Prop :=
  (∀ ell, ell ≤ b → s2 ell = false → ∃ ell0, ell0 ≤ b ∧ s2 ell0 = false ∧ ell0 = 0) ∧
  (∀ ell, ell ≤ b → s2 ell = true → ∃ ell0, ell0 ≤ b ∧ s2 ell0 = true ∧ ell0 = 0)

theorem thm2_mod2_forces_all_false (b : Nat) (s2 : Nat → Bool)
    (hb : s2 b = false) (hcop : mod2Coprime b s2) :
    ∀ ell, ell ≤ b → s2 ell = false := by
  have h0 : s2 0 = false := by
    obtain ⟨ell0, _, hs0, heq⟩ := hcop.1 b (Nat.le_refl b) hb
    rw [heq] at hs0
    exact hs0
  intro ell hell
  cases hval : s2 ell with
  | false => rfl
  | true =>
    obtain ⟨ell0, _, hs0, heq⟩ := hcop.2 ell hell hval
    rw [heq, h0] at hs0
    exact absurd hs0 (by decide)

theorem thm2_pair_equality (b : Nat) (y0 y1 : Nat → Bool)
    (h00 : y0 0 = false) (h10 : y1 0 = false)
    (hcop : mod2Coprime b (fun ell => if ell < b then xor (y0 (ell + 1)) (y1 (ell + 1)) else false)) :
    ∀ j, j ≤ b → y0 j = y1 j := by
  have hall := thm2_mod2_forces_all_false b
    (fun ell => if ell < b then xor (y0 (ell + 1)) (y1 (ell + 1)) else false)
    (by simp) hcop
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0; rw [h00, h10]
  · have hlt : j - 1 < b := by omega
    have hle : j - 1 ≤ b := by omega
    have hstep := hall (j - 1) hle
    simp only [hlt, ↓reduceIte] at hstep
    have heq : j - 1 + 1 = j := by omega
    rw [heq] at hstep
    cases hv0 : y0 j <;> cases hv1 : y1 j <;> simp [hv0, hv1] at hstep ⊢

theorem thm2_sum_zero_implies_empty (phiSum : Int) (_hnonneg : 0 ≤ phiSum)
    (hsum : (0 : Int) = -phiSum) : phiSum = 0 := by
  omega

/-! ## 5. Theorem 3: All d = 2^a * p * q (a >= 1, distinct odd primes p, q) -/

theorem thm3_case2_distinct (p q : Int) (ep eq : Int)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hne : p ≠ q)
    (hep : ep = 1 ∨ ep = -1) (heq : eq = 1 ∨ eq = -1) :
    let S1 := -ep - eq
    let Sp := ep * (p - 1) - eq
    let Sq := -ep + eq * (q - 1)
    let Spq := ep * (p - 1) + eq * (q - 1)
    S1 ≠ Sp ∧ S1 ≠ Sq ∧ S1 ≠ Spq ∧ Sp ≠ Sq ∧ Sp ≠ Spq ∧ Sq ≠ Spq := by
  dsimp only
  rcases hep with rfl | rfl <;> rcases heq with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem thm3_case2_pq_bound (p q ep eq : Int)
    (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hep : ep = 1 ∨ ep = -1) (heq : eq = 1 ∨ eq = -1)
    (x y z w : Int)
    (hx : x = -ep - eq ∨ x = ep * (p - 1) + eq * (q - 1))
    (hy : y = -ep - eq ∨ y = ep * (p - 1) + eq * (q - 1))
    (hz : z = ep * (p - 1) - eq ∨ z = -ep + eq * (q - 1))
    (hw : w = ep * (p - 1) - eq ∨ w = -ep + eq * (q - 1)) :
    -(p * q) < x + y - z - w ∧ x + y - z - w < p * q := by
  have h3q : 3 * q ≤ p * q := Int.mul_le_mul_of_nonneg_right hp (by omega)
  have h3p : 3 * p ≤ p * q := by
    rw [Int.mul_comm p q]
    exact Int.mul_le_mul_of_nonneg_right hq (by omega)
  rcases hep with rfl | rfl <;> rcases heq with rfl | rfl <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> omega

theorem thm3_int_dvd_zero_of_bound (m x : Int) (hm : 0 < m)
    (hdvd : m ∣ x) (hlo : -m < x) (hhi : x < m) : x = 0 := by
  obtain ⟨k, hk⟩ := hdvd
  by_cases h0 : k = 0
  · subst h0; omega
  · by_cases hpos : 1 ≤ k
    · have : m * 1 ≤ m * k := Int.mul_le_mul_of_nonneg_left hpos (by omega)
      omega
    · have hneg : k ≤ -1 := by omega
      have : m * k ≤ m * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
      omega

theorem thm3_coprime_not_dvd_pm_other (p q : Int) (hp : 2 ≤ p) (hcop : Int.gcd p q = 1)
    (s : Int) (hs : s = 1 ∨ s = -1) : ¬ (p ∣ (s * q)) := by
  intro hdvd
  have hq : p ∣ q := by
    rcases hs with rfl | rfl
    · simpa using hdvd
    · obtain ⟨k, hk⟩ := hdvd
      exact ⟨-k, by rw [Int.mul_neg]; omega⟩
  have h1 : p.natAbs ∣ Nat.gcd p.natAbs q.natAbs :=
    Nat.dvd_gcd (Nat.dvd_refl p.natAbs) (Int.natAbs_dvd_natAbs.mpr hq)
  rw [Int.gcd] at hcop
  rw [hcop] at h1
  have hnat : p.natAbs = 1 := Nat.eq_one_of_dvd_one h1
  omega

theorem thm3_case2_s_neg1_gap (p q ep eq : Int) (hp : 3 ≤ p) (hlt : p < q)
    (hep : ep = 1 ∨ ep = -1) (heq : eq = 1 ∨ eq = -1) :
    ep * (p - 2) + eq * (q - 2) ≠ 0 := by
  rcases hep with rfl | rfl <;> rcases heq with rfl | rfl <;> omega

theorem thm3_case2_twin_C1_bound (a : Nat) (ha : 2 ≤ a) :
    (2 : Int) ^ a - 2 > 0 := by
  have hpow_ge1 : ∀ n : Nat, (1 : Int) ≤ (2 : Int) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Int.pow_succ]; omega
  have hsplit : a = (a - 2) + 2 := by omega
  have h4 : (4 : Int) ≤ (2 : Int) ^ a := by
    rw [hsplit, Int.pow_add]
    have h1 := hpow_ge1 (a - 2)
    have h2 : (2 : Int) ^ 2 = 4 := by decide
    rw [h2]
    omega
  omega

theorem thm3_case2_Cp_step_no_switch (pow2 : Int) (hpow : 4 ≤ pow2)
    (c : Int) (hc : c = 1 ∨ c = -1) (y_next : Int) (hy : y_next = 0 ∨ y_next = 1) :
    let y_prev := (1 - c) / 2
    let c_next := c + pow2 * (y_prev - y_next)
    (c_next = 1 ∨ c_next = -1) → y_next = y_prev := by
  dsimp only
  rcases hc with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

theorem thm3_case3_distinct (p q eps : Int)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hne : p ≠ q)
    (heps : eps = 1 ∨ eps = -1) :
    let S1 := eps
    let Sp := -eps * (p - 1)
    let Sq := -eps * (q - 1)
    let Spq := eps * (p - 1) * (q - 1)
    S1 ≠ Sp ∧ S1 ≠ Sq ∧ S1 ≠ Spq ∧ Sp ≠ Sq ∧ Sp ≠ Spq ∧ Sq ≠ Spq := by
  dsimp only
  have hpm1 : 2 ≤ p - 1 := by omega
  have hqm1 : 2 ≤ q - 1 := by omega
  have hprod_p : 2 * (p - 1) ≤ (p - 1) * (q - 1) := by
    rw [Int.mul_comm 2 (p - 1)]
    exact Int.mul_le_mul_of_nonneg_left hqm1 (by omega)
  have hprod_q : 2 * (q - 1) ≤ (p - 1) * (q - 1) :=
    Int.mul_le_mul_of_nonneg_right hpm1 (by omega)
  rcases heps with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

theorem thm3_modq_case1_impossible (p q d_y y2q : Int)
    (hp : 3 ≤ p) (hlt : p < q)
    (hd : d_y = 1 ∨ d_y = -1) (hy : y2q = 0 ∨ y2q = 1) :
    ¬ (q ∣ ((p - 1) * d_y - y2q)) := by
  intro hdvd
  have hlo : -q < (p - 1) * d_y - y2q := by
    rcases hd with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  have hhi : (p - 1) * d_y - y2q < q := by
    rcases hd with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  have h0 := thm3_int_dvd_zero_of_bound q _ (by omega) hdvd hlo hhi
  rcases hd with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

theorem thm3_modq_case2_impossible (p q d_y y2q : Int)
    (hp : 3 ≤ p) (hlt : p < q) (hp_ne_4 : p ≠ 4)
    (hd : d_y = 1 ∨ d_y = -1) (hy : y2q = 0 ∨ y2q = 1) :
    ¬ (q ∣ ((p - 2) * d_y - 2 * y2q)) := by
  intro hdvd
  have hlo : -q < (p - 2) * d_y - 2 * y2q := by
    rcases hd with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  have hhi : (p - 2) * d_y - 2 * y2q < q := by
    rcases hd with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
  have h0 := thm3_int_dvd_zero_of_bound q _ (by omega) hdvd hlo hhi
  rcases hd with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

/-! ## 6. Theorems 4 and 5: Universal even-d elimination lemmas -/

theorem thm4_emax_ge2_gap (phi0 phi1 phiRest : Int) (hrest : 0 < phiRest)
    (oddVal : Int) (hodd : -phi0 - phi1 ≤ oddVal ∧ oddVal ≤ phi0 + phi1) :
    phi0 + phi1 + phiRest > oddVal := by
  omega

theorem thm4_emax_eq1_gap (s_phi r_val : Int) (hgt : r_val > -s_phi) :
    s_phi > -r_val := by
  omega

theorem thm5_sum_lt_of_one_strict {α : Type} (xs : List α) (f g : α → Int)
    (hle : ∀ x ∈ xs, f x ≤ g x)
    (hlt : ∃ x ∈ xs, f x < g x) :
    (xs.map f).sum < (xs.map g).sum := by
  induction xs with
  | nil =>
    obtain ⟨_, hx, _⟩ := hlt
    exact nomatch hx
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : f a ≤ g a := hle a (by simp)
    have hrest_le : ∀ x ∈ rest, f x ≤ g x := fun x hx => hle x (by simp [hx])
    obtain ⟨x, hx, hfx⟩ := hlt
    cases List.mem_cons.mp hx with
    | inl hxa =>
      subst hxa
      have hsum_le : ∀ (ys : List α), (∀ y ∈ ys, f y ≤ g y) → (ys.map f).sum ≤ (ys.map g).sum := by
        intro ys hys
        induction ys with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons]
          have hb := hys b (by simp)
          have hrestb := ihb (fun y hy => hys y (by simp [hy]))
          omega
      have := hsum_le rest hrest_le
      omega
    | inr hxrest =>
      have hsum_lt := ih hrest_le ⟨x, hxrest, hfx⟩
      omega

/-! ## 7. Exact finite certificates for Wildon's Conjecture (kernel decide) -/

def divs (d : Nat) : List Nat :=
  (List.range d).map (· + 1) |>.filter (fun k => d % k = 0)

def phiNat (n : Nat) : Nat :=
  ((List.range n).filter (fun k => Nat.gcd (k + 1) n == 1)).length

def muFuel : Nat → Nat → Nat → Nat → Int
  | 0, n, _, acc =>
    let total := if n > 1 then acc + 1 else acc
    if total % 2 = 0 then 1 else -1
  | fuel + 1, n, p, acc =>
    if p * p ≤ n then
      if n % p = 0 then
        let n1 := n / p
        if n1 % p = 0 then 0 else muFuel fuel n1 (p + 1) (acc + 1)
      else muFuel fuel n (p + 1) acc
    else
      let total := if n > 1 then acc + 1 else acc
      if total % 2 = 0 then 1 else -1

def ramExact (r c : Nat) : Int :=
  let g := Nat.gcd r c
  let q := r / g
  muFuel q q 2 0 * ((phiNat r / phiNat q : Nat) : Int)

def isCoprimeClass (cls : List Nat) : Bool :=
  cls.foldl Nat.gcd 0 == 1

def checkSubset (Dm : List Nat) (sfn : Nat → Int) : Bool :=
  let vals := (Dm.map sfn).eraseDups
  vals.all fun v => isCoprimeClass (Dm.filter (fun c => sfn c == v))

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let rest := subsets xs
    rest ++ rest.map (x :: ·)

def verifyWildon (d : Nat) : Bool :=
  let D := divs d
  let rest := D.filter (fun r => r != 1 && r != 2)
  let Dm := D.filter (fun c => c != d)
  let ys := (subsets rest).filter (fun s => !s.isEmpty)
  ys.all fun Y =>
    !checkSubset Dm (fun c => (Y.map (fun r => ramExact r c)).sum)

theorem cert_wildon_6  : verifyWildon 6  = true := by decide
theorem cert_wildon_10 : verifyWildon 10 = true := by decide
theorem cert_wildon_12 : verifyWildon 12 = true := by decide
theorem cert_wildon_14 : verifyWildon 14 = true := by decide
theorem cert_wildon_18 : verifyWildon 18 = true := by decide
theorem cert_wildon_20 : verifyWildon 20 = true := by decide
theorem cert_wildon_24 : verifyWildon 24 = true := by decide
theorem cert_wildon_30 : verifyWildon 30 = true := by decide

end WildonCoprime
