import Mathlib
import Target

open Finset

-- ============================================================
-- Part 1: Basic Ring.choose -> Nat.choose conversion
-- ============================================================

private lemma ring_choose_neg_eq (a k : ℕ) (ha : 1 ≤ a) :
    Ring.choose (-(a : ℤ)) k = (-1 : ℤ) ^ k * (Nat.choose (a + k - 1) k : ℤ) := by
  rw [Ring.choose_neg]
  have hcast : (a : ℤ) + (k : ℤ) - 1 = ((a + k - 1 : ℕ) : ℤ) := by omega
  rw [hcast, Ring.choose_natCast]
  rw [Int.negOnePow_def, Units.smul_def, zsmul_eq_mul]; simp

private lemma term_eq_nat_choose (m k : ℕ) (hm : 1 ≤ m) :
    Ring.choose (-(m : ℤ)) k * Ring.choose (-(3 * (m : ℤ))) k =
      ((Nat.choose (m + k - 1) k * Nat.choose (3 * m + k - 1) k : ℕ) : ℤ) := by
  have h3m : (3 * (m : ℤ)) = ((3 * m : ℕ) : ℤ) := by push_cast; ring
  rw [h3m, ring_choose_neg_eq m k hm, ring_choose_neg_eq (3 * m) k (by omega)]
  push_cast
  have hsq : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
    rw [← mul_pow]; norm_num
  calc (-1 : ℤ) ^ k * (Nat.choose (m + k - 1) k : ℤ) *
        ((-1 : ℤ) ^ k * (Nat.choose (3 * m + k - 1) k : ℤ))
      = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) *
        ((Nat.choose (m + k - 1) k : ℤ) * (Nat.choose (3 * m + k - 1) k : ℤ)) := by ring
    _ = (Nat.choose (m + k - 1) k : ℤ) * (Nat.choose (3 * m + k - 1) k : ℤ) := by
        rw [hsq, one_mul]

-- ============================================================
-- Part 2: Unit-square sum lemma & p ∤ k telescoping
-- ============================================================

private lemma zmod_mul_inv_of_units {N : ℕ} {a b : ZMod N} (ha : IsUnit a) (hb : IsUnit b) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : IsUnit (a * b) := ha.mul hb
  apply hab.mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ hab]
  symm
  calc a * b * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by ring
    _ = 1 * 1 := by rw [ZMod.mul_inv_of_unit _ ha, ZMod.mul_inv_of_unit _ hb]
    _ = 1 := one_mul 1

private lemma zmod_pow_self_eq_zero (p k : ℕ) : ((p : ZMod (p ^ k)) ^ k) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma unit_inv_sq_sum_eq_zero (p j : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hj : 1 ≤ j) :
    ∑ u ∈ (Finset.range (p ^ j)).filter (fun u => ¬ p ∣ u),
      ((u : ZMod (p ^ j))⁻¹) ^ 2 = 0 := by
  have hcop2 : Nat.Coprime 2 (p ^ j) := by
    apply Nat.Coprime.pow_right
    exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega) h; omega)).symm
  have hcop3 : Nat.Coprime 3 (p ^ j) := by
    apply Nat.Coprime.pow_right
    exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega) h; omega)).symm
  have hpos : 0 < p ^ j := pow_pos hp.pos j
  have : NeZero (p ^ j) := ⟨by omega⟩
  set S : ZMod (p ^ j) := ∑ u ∈ (Finset.range (p ^ j)).filter (fun u => ¬ p ∣ u),
      ((u : ZMod (p ^ j))⁻¹) ^ 2
  have h2u : IsUnit (2 : ZMod (p ^ j)) := (ZMod.isUnit_iff_coprime 2 (p ^ j)).mpr hcop2
  have h4S : S = (4 : ZMod (p ^ j)) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => (2 * u) % (p ^ j)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
      refine ⟨Nat.mod_lt _ hpos, ?_⟩
      intro hdvd
      have hd1 : p ∣ p ^ j := dvd_pow_self p (by omega)
      have hd2 : p ∣ 2 * u := by
        have hmod := Nat.div_add_mod (2 * u) (p ^ j)
        have : p ∣ p ^ j * (2 * u / p ^ j) + (2 * u) % p ^ j :=
          dvd_add (dvd_mul_of_dvd_left hd1 _) hdvd
        rwa [hmod] at this
      rcases hp.dvd_mul.mp hd2 with h2 | hu'
      · have := Nat.le_of_dvd (by omega) h2; omega
      · exact hu.2 hu'
    · intro u1 hu1 u2 hu2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at hu1 hu2
      have hz : ((2 * u1 : ℕ) : ZMod (p ^ j)) = ((2 * u2 : ℕ) : ZMod (p ^ j)) := by
        rw [← ZMod.natCast_mod (2 * u1), ← ZMod.natCast_mod (2 * u2), heq]
      push_cast at hz
      have hu_eq : (u1 : ZMod (p ^ j)) = (u2 : ZMod (p ^ j)) := h2u.mul_left_cancel hz
      have hval := congrArg ZMod.val hu_eq
      rw [ZMod.val_natCast_of_lt hu1.1, ZMod.val_natCast_of_lt hu2.1] at hval
      exact hval
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      let u := ZMod.val ((2 : ZMod (p ^ j))⁻¹ * (v : ZMod (p ^ j)))
      have hu_lt : u < p ^ j := ZMod.val_lt _
      have hu_cast : (u : ZMod (p ^ j)) = (2 : ZMod (p ^ j))⁻¹ * (v : ZMod (p ^ j)) :=
        ZMod.natCast_zmod_val _
      have h2u_eq : (2 * u) % p ^ j = v := by
        have h1 : ((2 * u : ℕ) : ZMod (p ^ j)) = (v : ZMod (p ^ j)) := by
          push_cast; rw [hu_cast, ← mul_assoc, ZMod.mul_inv_of_unit _ h2u, one_mul]
        have hval := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hv.1] at hval
        exact hval
      refine ⟨u, ?_, h2u_eq⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hu_lt, ?_⟩
      intro hdvd
      have hd1 : p ∣ p ^ j := dvd_pow_self p (by omega)
      have : p ∣ (2 * u) % p ^ j := by
        have hmod := Nat.div_add_mod (2 * u) (p ^ j)
        have h2 : p ∣ 2 * u := dvd_mul_of_dvd_right hdvd 2
        have h3 : p ∣ p ^ j * (2 * u / p ^ j) := dvd_mul_of_dvd_left hd1 _
        exact (Nat.dvd_add_right h3).mp (by rwa [hmod])
      rw [h2u_eq] at this
      exact hv.2 this
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      rw [ZMod.natCast_mod]
      push_cast
      have hcopu : Nat.Coprime u (p ^ j) := (hp.coprime_iff_not_dvd.mpr hu.2).symm.pow_right j
      have hu_unit : IsUnit (u : ZMod (p ^ j)) := (ZMod.isUnit_iff_coprime u (p ^ j)).mpr hcopu
      rw [zmod_mul_inv_of_units h2u hu_unit, mul_pow]
      have h2inv : (2 : ZMod (p ^ j)) * (2 : ZMod (p ^ j))⁻¹ = 1 := ZMod.mul_inv_of_unit 2 h2u
      symm
      calc (4 : ZMod (p ^ j)) * ((2 : ZMod (p ^ j))⁻¹ ^ 2 * (u : ZMod (p ^ j))⁻¹ ^ 2)
          = ((2 : ZMod (p ^ j)) * (2 : ZMod (p ^ j))⁻¹) ^ 2 * (u : ZMod (p ^ j))⁻¹ ^ 2 := by ring
        _ = 1 ^ 2 * (u : ZMod (p ^ j))⁻¹ ^ 2 := by rw [h2inv]
        _ = (u : ZMod (p ^ j))⁻¹ ^ 2 := by ring
  have h3S : S * (3 : ZMod (p ^ j)) = 0 := by
    have : (4 : ZMod (p ^ j)) * S - S = 0 := sub_eq_zero.mpr h4S.symm
    calc S * (3 : ZMod (p ^ j)) = (4 : ZMod (p ^ j)) * S - S := by ring
      _ = 0 := this
  have h3u : IsUnit (3 : ZMod (p ^ j)) := (ZMod.isUnit_iff_coprime 3 (p ^ j)).mpr hcop3
  exact h3u.mul_left_eq_zero.mp h3S

private lemma prod_Icc_split_dvd (p b s : ℕ) (hp : 0 < p) (hs : s < p) (f : ℕ → ℕ) :
    ∏ u ∈ Finset.Icc 1 (b * p + s), f u =
      (∏ i ∈ Finset.Icc 1 b, f (i * p)) *
      (∏ u ∈ (Finset.Icc 1 (b * p + s)).filter (fun u => ¬ p ∣ u), f u) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (b * p + s)) (fun u => p ∣ u)]
  congr 1
  symm
  refine Finset.prod_bij (fun i _ => i * p) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_filter] at hi ⊢
    exact ⟨⟨by nlinarith, by nlinarith⟩, dvd_mul_left p i⟩
  · intro i1 _ i2 _ h
    exact Nat.eq_of_mul_eq_mul_right hp h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu
    rcases hu.2 with ⟨i, rfl⟩
    refine ⟨i, ?_, mul_comm i p⟩
    simp only [Finset.mem_Icc]
    constructor
    · by_contra h0; push Not at h0; interval_cases i; omega
    · by_contra hgt; push Not at hgt; nlinarith
  · intro i _; rfl

private lemma prod_Icc_add_eq_choose_mul_fact (M K : ℕ) :
    ∏ u ∈ Finset.Icc 1 K, (M + u) = Nat.choose (M + K) K * K.factorial := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have h := Nat.add_one_mul_choose_eq (M + K) K
    have h1 : M + (K + 1) = M + K + 1 := by omega
    rw [h1, Nat.factorial_succ]
    calc Nat.choose (M + K) K * K.factorial * (M + K + 1)
        = ((M + K + 1) * Nat.choose (M + K) K) * K.factorial := by ring
      _ = (Nat.choose (M + K + 1) (K + 1) * (K + 1)) * K.factorial := by rw [h]
      _ = Nat.choose (M + K + 1) (K + 1) * ((K + 1) * K.factorial) := by ring

private lemma prod_Icc_id_eq_fact (K : ℕ) :
    ∏ u ∈ Finset.Icc 1 K, u = K.factorial := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

-- ============================================================

private def padicGe (p e : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Nat.Coprime b p ∧ q = ((p : ℚ) ^ e) * (a : ℚ) / (b : ℚ)

private lemma padicGe_zero (p e : ℕ) : padicGe p e 0 :=
  ⟨0, 1, Nat.coprime_one_left p, by simp⟩

private lemma padicGe_mono {p e1 e2 : ℕ} {q : ℚ} (h : padicGe p e2 q) (hle : e1 ≤ e2) :
    padicGe p e1 q := by
  rcases h with ⟨a, b, hcop, hq⟩
  refine ⟨a * (p : ℤ) ^ (e2 - e1), b, hcop, ?_⟩
  rw [hq]
  push_cast
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hle, mul_comm]

private lemma padicGe_add {p e : ℕ} {q1 q2 : ℚ} (h1 : padicGe p e q1) (h2 : padicGe p e q2)
    (hp : Nat.Prime p) : padicGe p e (q1 + q2) := by
  rcases h1 with ⟨a1, b1, hc1, rfl⟩
  rcases h2 with ⟨a2, b2, hc2, rfl⟩
  have hb1 : (b1 : ℚ) ≠ 0 := by
    have : b1 ≠ 0 := by intro h; subst h; simp [Nat.coprime_zero_left] at hc1; exact hp.ne_one hc1
    exact Nat.cast_ne_zero.mpr this
  have hb2 : (b2 : ℚ) ≠ 0 := by
    have : b2 ≠ 0 := by intro h; subst h; simp [Nat.coprime_zero_left] at hc2; exact hp.ne_one hc2
    exact Nat.cast_ne_zero.mpr this
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, hc1.mul_left hc2, ?_⟩
  push_cast
  field_simp [hb1, hb2]

private lemma padicGe_neg {p e : ℕ} {q : ℚ} (h : padicGe p e q) : padicGe p e (-q) := by
  rcases h with ⟨a, b, hc, rfl⟩
  refine ⟨-a, b, hc, ?_⟩
  push_cast; ring

private lemma padicGe_sub {p e : ℕ} {q1 q2 : ℚ} (h1 : padicGe p e q1) (h2 : padicGe p e q2)
    (hp : Nat.Prime p) : padicGe p e (q1 - q2) := by
  rw [sub_eq_add_neg]
  exact padicGe_add h1 (padicGe_neg h2) hp

private lemma padicGe_mul {p e1 e2 : ℕ} {q1 q2 : ℚ} (h1 : padicGe p e1 q1) (h2 : padicGe p e2 q2) :
    padicGe p (e1 + e2) (q1 * q2) := by
  rcases h1 with ⟨a1, b1, hc1, rfl⟩
  rcases h2 with ⟨a2, b2, hc2, rfl⟩
  refine ⟨a1 * a2, b1 * b2, hc1.mul_left hc2, ?_⟩
  push_cast
  rw [pow_add]
  ring

private lemma padicGe_pow {p e : ℕ} {q : ℚ} (h : padicGe p e q) (k : ℕ) :
    padicGe p (k * e) (q ^ k) := by
  induction k with
  | zero => exact ⟨1, 1, Nat.coprime_one_left p, by simp⟩
  | succ k ih =>
    rw [pow_succ, Nat.add_mul, one_mul]
    exact padicGe_mul ih h

private lemma padicGe_sum {ι : Type*} {p e : ℕ} (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, padicGe p e (f i)) : padicGe p e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicGe_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact padicGe_add (hf x (Finset.mem_insert_self x s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) hp

private lemma padicGe_int {p e : ℕ} {z : ℤ} (hd : (p : ℤ) ^ e ∣ z) : padicGe p e (z : ℚ) := by
  rcases hd with ⟨c, rfl⟩
  refine ⟨c, 1, Nat.coprime_one_left p, ?_⟩
  push_cast; ring

private lemma padicGe_int_zero (p : ℕ) (z : ℤ) : padicGe p 0 (z : ℚ) :=
  ⟨z, 1, Nat.coprime_one_left p, by simp⟩

private lemma padicGe_int_iff {p e : ℕ} {z : ℤ} (hp : Nat.Prime p) :
    padicGe p e (z : ℚ) ↔ (p : ℤ) ^ e ∣ z := by
  constructor
  · intro ⟨a, b, hc, hq⟩
    have hb0 : b ≠ 0 := by intro h; subst h; simp [Nat.coprime_zero_left] at hc; exact hp.ne_one hc
    have hb_q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    have hmul : (z : ℚ) * (b : ℚ) = (p : ℚ) ^ e * (a : ℚ) := by
      rw [hq]; field_simp [hb_q]
    have hmul_z : z * (b : ℤ) = (p : ℤ) ^ e * a := by exact_mod_cast hmul
    have hcop_z : IsCoprime ((p : ℤ) ^ e) (b : ℤ) := by
      have : Nat.Coprime (p ^ e) b := (hc.pow_right e).symm
      exact_mod_cast this.isCoprime
    exact hcop_z.dvd_of_dvd_mul_right ⟨a, hmul_z⟩
  · exact padicGe_int

private lemma padicGe_div_nat {p e1 e2 k : ℕ} {q : ℚ} (hp : Nat.Prime p) (hk : 0 < k)
    (h : padicGe p e1 q) (hle : e2 + padicValNat p k ≤ e1) :
    padicGe p e2 (q / (k : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p k
  have hpow_dvd : p ^ v ∣ k := pow_padicValNat_dvd
  set c := k / p ^ v
  have hk_eq : k = p ^ v * c := (Nat.mul_div_cancel' hpow_dvd).symm
  have hc_cop : Nat.Coprime c p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hpow_succ : p ^ (v + 1) ∣ k := by
      rw [hk_eq, pow_succ]
      rcases hd with ⟨w, hw⟩
      exact ⟨w, by rw [hw]; ring⟩
    have hv_ge : v + 1 ≤ padicValNat p k :=
      (padicValNat_dvd_iff_le (Nat.ne_of_gt hk)).mp hpow_succ
    omega
  rcases h with ⟨a, b, hb_cop, hq⟩
  refine ⟨a * (p : ℤ) ^ (e1 - (e2 + v)), b * c, hb_cop.mul_left hc_cop, ?_⟩
  rw [hq, hk_eq]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  push_cast
  have hpe : (p : ℚ) ^ e1 = (p : ℚ) ^ e2 * (p : ℚ) ^ v * (p : ℚ) ^ (e1 - (e2 + v)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle]
  rw [hpe]
  field_simp [hp0]

private lemma padicGe_of_mul_coprime {p e c : ℕ} {q : ℚ} (hp : Nat.Prime p)
    (hc : Nat.Coprime c p) (h : padicGe p e ((c : ℚ) * q)) : padicGe p e q := by
  rcases h with ⟨a, b, hb, hq⟩
  have hc0 : c ≠ 0 := by intro h0; subst h0; simp [Nat.coprime_zero_left] at hc; exact hp.ne_one hc
  have hcq : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  refine ⟨a, b * c, hb.mul_left hc, ?_⟩
  have : q = ((c : ℚ) * q) / (c : ℚ) := by field_simp [hcq]
  rw [this, hq]
  push_cast
  field_simp [hcq]

private lemma padicValNat_lt_self {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    padicValNat p k < k := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow : p ^ padicValNat p k ≤ k := Nat.le_of_dvd hk pow_padicValNat_dvd
  have hlt : padicValNat p k < 2 ^ padicValNat p k := Nat.lt_two_pow_self
  have h2p : 2 ^ padicValNat p k ≤ p ^ padicValNat p k := Nat.pow_le_pow_left hp.two_le _
  omega

private lemma padicValNat_factorial_bound {p m : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    4 * padicValNat p m.factorial ≤ m := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ : ∃ b, Nat.log p m < b := ⟨Nat.log p m + 1, Nat.lt_succ_self _⟩
  rw [padicValNat_factorial hb]
  have hstep : ∀ k : ℕ, (p - 1) * ∑ i ∈ Finset.Ico 1 (k + 1), m / p ^ i + m / p ^ k ≤ m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), mul_add]
      have hdiv : p * (m / p ^ (k + 1)) ≤ m / p ^ k := by
        rw [Nat.le_div_iff_mul_le (pow_pos hp.pos k)]
        calc p * (m / p ^ (k + 1)) * p ^ k = (m / p ^ (k + 1)) * p ^ (k + 1) := by rw [pow_succ']; ring
          _ ≤ m := Nat.div_mul_le_self m (p ^ (k + 1))
      have hsub : (p - 1) * (m / p ^ (k + 1)) + m / p ^ (k + 1) = p * (m / p ^ (k + 1)) := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ p)
        calc (p - 1) * (m / p ^ (k + 1)) + m / p ^ (k + 1)
            = ((p - 1) + 1) * (m / p ^ (k + 1)) := by ring
          _ = p * (m / p ^ (k + 1)) := by rw [this]
      omega
  have hle : (p - 1) * ∑ i ∈ Finset.Ico 1 b, m / p ^ i ≤ m := by
    cases b with
    | zero => simp
    | succ b => exact Nat.le_of_add_right_le (hstep b)
  have hp4 : 4 ≤ p - 1 := by omega
  nlinarith

-- ============================================================
-- Part 3B: Wolstenholme's theorem (p >= 5)
-- ============================================================

private lemma wolstenholme_padicGe (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    padicGe p 2 (∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (t : ℚ)) := by
  have hcop2 : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega) h; omega)).symm
  apply padicGe_of_mul_coprime hp hcop2
  -- 2 * ∑ 1/t = p * ∑ 1 / (t * (p - t))
  have hpair : (2 : ℚ) * ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (t : ℚ) =
      (p : ℚ) * ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) := by
    have hrev : ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (t : ℚ) =
        ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((p - t : ℕ) : ℚ) := by
      refine Finset.sum_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro t1 ht1 t2 ht2 h; simp only [Finset.mem_Icc] at ht1 ht2; omega
      · intro t ht; refine ⟨p - t, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at ht ⊢; omega)
      · intro t ht; simp only [Finset.mem_Icc] at ht; rw [Nat.sub_sub_self (by omega)]
    have h2 : (2 : ℚ) * ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (t : ℚ) =
        ∑ t ∈ Finset.Icc 1 (p - 1), ((1 : ℚ) / (t : ℚ) + (1 : ℚ) / ((p - t : ℕ) : ℚ)) := by
      rw [two_mul, Finset.sum_add_distrib]
      conv_lhs => rhs; rw [hrev]
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    simp only [Finset.mem_Icc] at ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpt0 : ((p - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : (t : ℚ) + ((p - t : ℕ) : ℚ) = (p : ℚ) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
    push_cast
    field_simp [ht0, hpt0]
    linarith
  rw [show ((2 : ℕ) : ℚ) = (2 : ℚ) by norm_num, hpair]
  have hp1 : padicGe p 1 (p : ℚ) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
  have hsum1 : padicGe p 1 (∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ)) := by
    set B : ℕ := ∏ t ∈ Finset.Icc 1 (p - 1), (t * (p - t))
    have hB_cop : Nat.Coprime B p := by
      refine Nat.coprime_prod_left_iff.mpr (fun t ht => ?_)
      simp only [Finset.mem_Icc] at ht
      have h1 : Nat.Coprime t p :=
        (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
      have h2 : Nat.Coprime (p - t) p :=
        (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
      exact h1.mul_left h2
    have hB_ne : (B : ℚ) ≠ 0 := by
      have : B ≠ 0 := by intro h; rw [h, Nat.coprime_zero_left] at hB_cop; exact hp.ne_one hB_cop
      exact Nat.cast_ne_zero.mpr this
    set A : ℕ := ∑ t ∈ Finset.Icc 1 (p - 1), B / (t * (p - t))
    have hAB : ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) = (A : ℚ) / (B : ℚ) := by
      rw [eq_div_iff hB_ne, Finset.sum_mul, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have hd : t * (p - t) ∣ B := Finset.dvd_prod_of_mem _ ht
      simp only [Finset.mem_Icc] at ht
      have htn : ((t * (p - t) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      rw [one_div_mul_eq_div, div_eq_iff htn, ← Nat.cast_mul, Nat.div_mul_cancel hd]
    have hA_dvd : p ∣ A := by
      rw [← pow_one p, ← ZMod.natCast_eq_zero_iff]
      have : Fact p.Prime := ⟨hp⟩
      have hunit1 := unit_inv_sq_sum_eq_zero p 1 hp hp5 le_rfl
      have hAz : (A : ZMod (p ^ 1)) = -(B : ZMod (p ^ 1)) *
          ∑ t ∈ (Finset.range (p ^ 1)).filter (fun u => ¬ p ∣ u), ((t : ZMod (p ^ 1))⁻¹) ^ 2 := by
        have hfilt : (Finset.range (p ^ 1)).filter (fun u => ¬ p ∣ u) = Finset.Icc 1 (p - 1) := by
          rw [pow_one]
          ext u
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          constructor
          · rintro ⟨hu, hnd⟩
            have hu0 : u ≠ 0 := by intro h0; subst h0; exact hnd (dvd_zero p)
            omega
          · rintro ⟨h1, h2⟩
            refine ⟨by omega, fun hd => by have := Nat.le_of_dvd (by omega) hd; omega⟩
        rw [hfilt]
        simp only [A, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t ht => ?_)
        have hd : t * (p - t) ∣ B := Finset.dvd_prod_of_mem _ ht
        simp only [Finset.mem_Icc] at ht
        have ht_cop : Nat.Coprime t (p ^ 1) := by
          rw [pow_one]
          exact (hp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega) h; omega)).symm
        have ht_u : IsUnit (t : ZMod (p ^ 1)) := (ZMod.isUnit_iff_coprime t (p ^ 1)).mpr ht_cop
        have hpt_eq : ((p - t : ℕ) : ZMod (p ^ 1)) = -(t : ZMod (p ^ 1)) := by
          have : ((p - t : ℕ) : ZMod (p ^ 1)) + (t : ZMod (p ^ 1)) = 0 := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]; exact (ZMod.natCast_eq_zero_iff p (p ^ 1)).mpr (by simp)
          exact eq_neg_of_add_eq_zero_left this
        have hdiv_z : ((B / (t * (p - t)) : ℕ) : ZMod (p ^ 1)) * ((t * (p - t) : ℕ) : ZMod (p ^ 1)) =
            (B : ZMod (p ^ 1)) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel hd]
        rw [Nat.cast_mul, hpt_eq] at hdiv_z
        have hsq_u : IsUnit ((t : ZMod (p ^ 1)) ^ 2) := ht_u.pow 2
        apply hsq_u.mul_right_cancel
        calc ((B / (t * (p - t)) : ℕ) : ZMod (p ^ 1)) * (t : ZMod (p ^ 1)) ^ 2
            = -(((B / (t * (p - t)) : ℕ) : ZMod (p ^ 1)) * ((t : ZMod (p ^ 1)) * -(t : ZMod (p ^ 1)))) := by ring
          _ = -(B : ZMod (p ^ 1)) := by rw [hdiv_z]
          _ = -(B : ZMod (p ^ 1)) * (((t : ZMod (p ^ 1))⁻¹ * (t : ZMod (p ^ 1))) ^ 2) := by
              rw [ZMod.inv_mul_of_unit _ ht_u, one_pow, mul_one]
          _ = -(B : ZMod (p ^ 1)) * (t : ZMod (p ^ 1))⁻¹ ^ 2 * (t : ZMod (p ^ 1)) ^ 2 := by ring
      rw [hAz, hunit1, mul_zero]
    rcases hA_dvd with ⟨a, ha⟩
    refine ⟨a, B, hB_cop, ?_⟩
    rw [hAB, ha]
    push_cast; ring
  have hres := padicGe_mul hp1 hsum1
  simpa using hres

private lemma wolstenholme_half_sum (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    padicGe p 3 ((p : ℚ) ^ 2 *
      ∑ t ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ)) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hhalf : (p : ℚ) * ∑ t ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) =
      ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (t : ℚ) := by
    set h := (p - 1) / 2
    have hp_eq : p - 1 = h + h := by omega
    have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hrev : ∑ t ∈ Finset.Icc (h + 1) (p - 1), (1 : ℚ) / (t : ℚ) =
        ∑ t ∈ Finset.Icc 1 h, (1 : ℚ) / ((p - t : ℕ) : ℚ) := by
      symm
      refine Finset.sum_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro t1 ht1 t2 ht2 heq; simp only [Finset.mem_Icc] at ht1 ht2; omega
      · intro t ht; refine ⟨p - t, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at ht ⊢; omega)
      · intro t _; rfl
    rw [hrev, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    simp only [Finset.mem_Icc] at ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpt0 : ((p - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : (t : ℚ) + ((p - t : ℕ) : ℚ) = (p : ℚ) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
    push_cast
    field_simp [ht0, hpt0]
    linarith
  have h1 : (p : ℚ) ^ 2 * ∑ t ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) =
      (p : ℚ) * ∑ t ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (t : ℚ) := by
    rw [← hhalf]; ring
  rw [h1]
  have hp1 : padicGe p 1 (p : ℚ) := ⟨1, 1, Nat.coprime_one_left p, by simp⟩
  have hres := padicGe_mul hp1 (wolstenholme_padicGe p hp hp5)
  simpa using hres

-- ============================================================
-- Part 3C: Odd Faulhaber polynomials for ∑ (m * (m + 1)) ^ k
-- ============================================================

private noncomputable def fallingPoly (r : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℤ))

private lemma fallingPoly_monic (r : ℕ) : (fallingPoly r).Monic := by
  unfold fallingPoly
  refine Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)

private lemma fallingPoly_natDegree (r : ℕ) : (fallingPoly r).natDegree = r := by
  unfold fallingPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
  have : ∀ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℤ)).natDegree = 1 :=
    fun i _ => Polynomial.natDegree_X_sub_C (i : ℤ)
  rw [Finset.sum_congr rfl this]
  simp

private lemma fallingPoly_eval_zero (r : ℕ) (hr : 1 ≤ r) : (fallingPoly r).eval 0 = 0 := by
  unfold fallingPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < r)) ?_
  simp

private lemma fallingPoly_diff (r : ℕ) :
    (fallingPoly (r + 1)).comp (Polynomial.X + 1) - fallingPoly (r + 1) =
      Polynomial.C ((r + 1 : ℕ) : ℤ) * fallingPoly r := by
  unfold fallingPoly
  rw [Polynomial.prod_comp]
  have hcomp : ∏ i ∈ Finset.range (r + 1), (Polynomial.X - Polynomial.C (i : ℤ)).comp (Polynomial.X + 1) =
      (Polynomial.X + 1) * ∏ i ∈ Finset.range r, (Polynomial.X - Polynomial.C (i : ℤ)) := by
    rw [Finset.prod_range_succ']
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_zero, map_zero, sub_zero]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
    ring
  rw [hcomp, Finset.prod_range_succ]
  simp only [Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
  ring

private lemma poly_in_falling_basis :
    ∀ (d : ℕ) (f : Polynomial ℤ), f.natDegree ≤ d →
      ∃ c : ℕ → ℤ, f = ∑ r ∈ Finset.range (d + 1), Polynomial.C (c r) * fallingPoly r := by
  intro d
  induction d with
  | zero =>
    intro f hf
    refine ⟨fun _ => f.coeff 0, ?_⟩
    rw [Finset.sum_range_one]
    simp only [fallingPoly, Finset.range_zero, Finset.prod_empty, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)
  | succ d ih =>
    intro f hf
    set a := f.coeff (d + 1)
    set g := f - Polynomial.C a * fallingPoly (d + 1)
    have hg_deg : g.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun m hm => ?_)
      simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hmd : m = d + 1
      · subst hmd
        have hlc : (fallingPoly (d + 1)).coeff (d + 1) = 1 := by
          have hd := fallingPoly_natDegree (d + 1)
          have hm := (fallingPoly_monic (d + 1)).leadingCoeff
          rw [Polynomial.leadingCoeff, hd] at hm
          exact hm
        rw [hlc, mul_one, sub_self]
      · have hmgt : d + 1 < m := by omega
        have hf0 : f.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hfp0 : (fallingPoly (d + 1)).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [fallingPoly_natDegree]; omega)
        rw [hf0, hfp0, mul_zero, sub_zero]
    rcases ih g hg_deg with ⟨c, hc⟩
    refine ⟨fun r => if r = d + 1 then a else c r, ?_⟩
    rw [Finset.sum_range_succ]
    have hsum_eq : ∑ r ∈ Finset.range (d + 1), Polynomial.C (if r = d + 1 then a else c r) * fallingPoly r =
        ∑ r ∈ Finset.range (d + 1), Polynomial.C (c r) * fallingPoly r := by
      refine Finset.sum_congr rfl (fun r hr => ?_)
      rw [Finset.mem_range] at hr
      simp [Nat.ne_of_lt hr]
    rw [hsum_eq, ← hc]
    simp only [ite_true, g]
    ring

private lemma odd_pow_sub_dvd (j : ℕ) (a b : ℤ) :
    a * b * (a + b) ∣ ((a + b) ^ (2 * j + 1) - a ^ (2 * j + 1) - b ^ (2 * j + 1)) := by
  cases j with
  | zero => simp
  | succ j =>
    set n := 2 * (j + 1) + 1
    have hbin : (a + b) ^ n - a ^ n - b ^ n =
        a * b * ∑ i ∈ Finset.Icc 1 (n - 1), (Nat.choose n i : ℤ) * a ^ (i - 1) * b ^ (n - 1 - i) := by
      rw [add_pow]
      have hsplit : Finset.range (n + 1) = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0_notin : (0 : ℕ) ∉ insert n (Finset.Icc 1 (n - 1)) := by simp [n]
      have hn_notin : n ∉ Finset.Icc 1 (n - 1) := by simp [n]
      rw [hsplit, Finset.sum_insert h0_notin, Finset.sum_insert hn_notin]
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.choose_self, Nat.sub_self, Nat.sub_zero]
      rw [Finset.mul_sum]
      have hsub : b ^ n + (a ^ n + ∑ x ∈ Finset.Icc 1 (n - 1), a ^ x * b ^ (n - x) * ↑(n.choose x)) -
          a ^ n - b ^ n = ∑ x ∈ Finset.Icc 1 (n - 1), a ^ x * b ^ (n - x) * ↑(n.choose x) := by ring
      rw [hsub]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [Finset.mem_Icc] at hi
      have h1 : a ^ i = a * a ^ (i - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hi.1, pow_succ']
      have h2 : b ^ (n - i) = b * b ^ (n - 1 - i) := by
        have : n - i = (n - 1 - i) + 1 := by omega
        rw [this, pow_succ']
      rw [h1, h2]; ring
    rw [hbin]
    apply mul_dvd_mul_left
    -- Show (a + b) ∣ ∑ i ∈ Icc 1 (n - 1), C(n, i) * a^(i - 1) * b^(n - 1 - i)
    have hmod : a ≡ -b [ZMOD (a + b)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
    have hsum_mod : (∑ i ∈ Finset.Icc 1 (n - 1), (Nat.choose n i : ℤ) * a ^ (i - 1) * b ^ (n - 1 - i)) ≡
        (∑ i ∈ Finset.Icc 1 (n - 1), (Nat.choose n i : ℤ) * (-b) ^ (i - 1) * b ^ (n - 1 - i)) [ZMOD (a + b)] := by
      refine Int.ModEq.sum (fun i _ => ?_)
      exact ((Int.ModEq.refl _).mul (hmod.pow (i - 1))).mul (Int.ModEq.refl _)
    have hrhs_zero : ∑ i ∈ Finset.Icc 1 (n - 1), (Nat.choose n i : ℤ) * (-b) ^ (i - 1) * b ^ (n - 1 - i) = 0 := by
      have hterm : ∀ i ∈ Finset.Icc 1 (n - 1),
          (Nat.choose n i : ℤ) * (-b) ^ (i - 1) * b ^ (n - 1 - i) =
          b ^ (n - 2) * ((Nat.choose n i : ℤ) * (-1 : ℤ) ^ (i - 1)) := by
        intro i hi
        simp only [Finset.mem_Icc] at hi
        rw [neg_eq_neg_one_mul, mul_pow]
        have hexp : (i - 1) + (n - 1 - i) = n - 2 := by omega
        calc (Nat.choose n i : ℤ) * ((-1 : ℤ) ^ (i - 1) * b ^ (i - 1)) * b ^ (n - 1 - i)
            = (b ^ (i - 1) * b ^ (n - 1 - i)) * ((Nat.choose n i : ℤ) * (-1 : ℤ) ^ (i - 1)) := by ring
          _ = b ^ (n - 2) * ((Nat.choose n i : ℤ) * (-1 : ℤ) ^ (i - 1)) := by rw [← pow_add, hexp]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have halt : ∑ i ∈ Finset.Icc 1 (n - 1), (Nat.choose n i : ℤ) * (-1 : ℤ) ^ (i - 1) = 0 := by
        have h0 : ((-1 : ℤ) + 1) ^ n = 0 := by simp [n]
        rw [add_pow] at h0
        have hsplit : Finset.range (n + 1) = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        have h0_notin : (0 : ℕ) ∉ insert n (Finset.Icc 1 (n - 1)) := by simp [n]
        have hn_notin : n ∉ Finset.Icc 1 (n - 1) := by simp [n]
        rw [hsplit, Finset.sum_insert h0_notin, Finset.sum_insert hn_notin] at h0
        simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
          Nat.choose_self] at h0
        have hneg : (-1 : ℤ) ^ n = -1 := by
          simp only [n, pow_succ, pow_mul]; norm_num
        rw [hneg] at h0
        have hsum0 : ∑ i ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ i * (Nat.choose n i : ℤ) = 0 := by linarith
        have hneg_sum : ∑ i ∈ Finset.Icc 1 (n - 1), (Nat.choose n i : ℤ) * (-1 : ℤ) ^ (i - 1) =
            -(∑ i ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ i * (Nat.choose n i : ℤ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          simp only [Finset.mem_Icc] at hi
          have : (-1 : ℤ) ^ i = (-1 : ℤ) * (-1 : ℤ) ^ (i - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hi.1, pow_succ']
          rw [this]; ring
        rw [hneg_sum, hsum0, neg_zero]
      rw [halt, mul_zero]
    rw [hrhs_zero] at hsum_mod
    exact Int.modEq_zero_iff_dvd.mp hsum_mod

private lemma odd_faulhaber_dvd (k : ℕ) (_hk : 1 ≤ k) :
    ∃ R : Polynomial ℤ,
      (∀ n : ℕ, ((R.eval (n : ℤ) : ℤ) : ℚ) =
        ((2 * k + 1).factorial : ℚ) * ∑ m ∈ Finset.range n, ((m * (m + 1) : ℕ) : ℚ) ^ k) ∧
      (∀ a b : ℤ, a * b * (a + b) ∣ (R.eval (a + b) - R.eval a - R.eval b)) ∧
      (∀ M : ℤ, M ^ 5 ∣ ((R.eval (4 * M) - R.eval (3 * M) - R.eval M) -
        6 * (R.eval (2 * M) - R.eval M - R.eval M))) := by
  set f : Polynomial ℤ := (Polynomial.X * (Polynomial.X + 1)) ^ k
  have hf_deg : f.natDegree ≤ 2 * k := by
    calc f.natDegree ≤ k * (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ k * 2 := by
          apply Nat.mul_le_mul_left
          calc (Polynomial.X * (Polynomial.X + 1) : Polynomial ℤ).natDegree
              ≤ (Polynomial.X : Polynomial ℤ).natDegree + (Polynomial.X + 1 : Polynomial ℤ).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 1 + 1 := by simp
            _ = 2 := rfl
      _ = 2 * k := mul_comm k 2
  rcases poly_in_falling_basis (2 * k) f hf_deg with ⟨c, hc⟩
  set F := (2 * k + 1).factorial
  set R : Polynomial ℤ :=
    ∑ r ∈ Finset.range (2 * k + 1), Polynomial.C (c r * ((F / (r + 1) : ℕ) : ℤ)) * fallingPoly (r + 1)
  have hR_zero : R.eval 0 = 0 := by
    simp only [R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    rw [fallingPoly_eval_zero (r + 1) (by omega), mul_zero]
  have hR_diff : R.comp (Polynomial.X + 1) - R = Polynomial.C (F : ℤ) * f := by
    simp only [R, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, ← Finset.sum_sub_distrib]
    rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    rw [← mul_sub, fallingPoly_diff, ← mul_assoc, ← Polynomial.C_mul, ← mul_assoc, ← Polynomial.C_mul]
    have hdvd : r + 1 ∣ F := Nat.dvd_factorial (by omega) (by omega)
    congr 2
    have hmul : ((F / (r + 1) : ℕ) : ℤ) * ((r + 1 : ℕ) : ℤ) = (F : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    calc c r * ↑(F / (r + 1)) * ↑(r + 1) = c r * (↑(F / (r + 1)) * ↑(r + 1)) := by ring
      _ = c r * ↑F := by rw [hmul]
      _ = ↑F * c r := mul_comm _ _
  have hR_eval : ∀ n : ℕ, ((R.eval (n : ℤ) : ℤ) : ℚ) =
      (F : ℚ) * ∑ m ∈ Finset.range n, ((m * (m + 1) : ℕ) : ℚ) ^ k := by
    intro n
    induction n with
    | zero => simp [hR_zero]
    | succ n ih =>
      have hstep : R.eval ((n : ℤ) + 1) - R.eval (n : ℤ) = (F : ℤ) * ((n : ℤ) * ((n : ℤ) + 1)) ^ k := by
        have := congrArg (Polynomial.eval (n : ℤ)) hR_diff
        simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          f, Polynomial.eval_pow] at this
        exact this
      have hstep_q : ((R.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) =
          ((R.eval (n : ℤ) : ℤ) : ℚ) + (F : ℚ) * ((n * (n + 1) : ℕ) : ℚ) ^ k := by
        have hstep_z : R.eval ((n + 1 : ℕ) : ℤ) = R.eval (n : ℤ) + (F : ℤ) * ((n * (n + 1) : ℕ) : ℤ) ^ k := by
          push_cast; linarith
        rw [hstep_z, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_natCast]
      rw [hstep_q, ih, Finset.sum_range_succ, mul_add]; ring
  -- Prove R is odd: Q = R + R.comp (-X) = 0
  have hR_odd : R.comp (-Polynomial.X) = -R := by
    set Q : Polynomial ℤ := R + R.comp (-Polynomial.X)
    have hQ0 : Q.eval 0 = 0 := by simp [Q, hR_zero]
    have hQ_step : Q.comp (Polynomial.X + 1) = Q := by
      have h1 := hR_diff
      have h2 := congrArg (fun P => P.comp (-Polynomial.X - 1)) hR_diff
      simp only [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp] at h2
      have hsimp : (-Polynomial.X - 1 + 1 : Polynomial ℤ) = -Polynomial.X := by ring
      rw [hsimp] at h2
      have hf_sym : f.comp (-Polynomial.X - 1) = f := by
        simp only [f, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.add_comp,
          Polynomial.X_comp, Polynomial.one_comp]
        congr 1; ring
      rw [hf_sym] at h2
      have h3 : R.comp (Polynomial.X + 1) - R = R.comp (-Polynomial.X) - R.comp (-Polynomial.X - 1) := by
        rw [h1, h2]
      have h4 : (-Polynomial.X : Polynomial ℤ).comp (Polynomial.X + 1) = -Polynomial.X - 1 := by
        simp; ring
      simp only [Q, Polynomial.add_comp, Polynomial.comp_assoc, h4]
      linear_combination h3
    have hQ_nat : ∀ n : ℕ, Q.eval (n : ℤ) = 0 := by
      intro n
      induction n with
      | zero => simpa using hQ0
      | succ n ih =>
        have := congrArg (Polynomial.eval (n : ℤ)) hQ_step
        simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at this
        push_cast; rw [this, ih]
    have hQ_zero : Q = 0 := by
      by_contra hne
      have hfin : (Q.roots.toFinset : Finset ℤ).card < (Q.roots.toFinset.card + 1) := Nat.lt_succ_self _
      have hsub : (Finset.range (Q.roots.toFinset.card + 1)).image (fun n : ℕ => (n : ℤ)) ⊆
          Q.roots.toFinset := by
        intro z hz
        simp only [Finset.mem_image, Finset.mem_range] at hz
        rcases hz with ⟨n, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hQ_nat n
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
      omega
    exact eq_neg_of_add_eq_zero_right hQ_zero
  have heven : ∀ m : ℕ, Even m → R.coeff m = 0 := by
    intro m ⟨t, ht⟩
    have h := congrArg (fun P => P.coeff m) hR_odd
    simp only [Polynomial.coeff_neg] at h
    have hneg_coeff : ∀ (P : Polynomial ℤ) (m : ℕ),
        (P.comp (-Polynomial.X)).coeff m = (-1 : ℤ) ^ m * P.coeff m := by
      intro P
      refine Polynomial.induction_on' P ?_ ?_
      · intro p1 p2 ih1 ih2 m
        simp only [Polynomial.add_comp, Polynomial.coeff_add, ih1, ih2]; ring
      · intro d a m
        rw [Polynomial.monomial_comp, neg_eq_neg_one_mul, mul_pow]
        have h1 : Polynomial.C a * ((-1 : Polynomial ℤ) ^ d * Polynomial.X ^ d) =
            Polynomial.monomial d (a * (-1 : ℤ) ^ d) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow,
            Polynomial.C_neg, Polynomial.C_1]; ring
        rw [h1, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
        split_ifs with hdm
        · subst hdm; ring
        · ring
    rw [hneg_coeff R m, ht, ← two_mul, pow_mul] at h
    norm_num at h
    rw [ht, ← two_mul]
    linarith
  refine ⟨R, hR_eval, fun a b => ?_, fun M => ?_⟩
  · have hexpand : ∀ z : ℤ, R.eval z = ∑ i ∈ Finset.range (R.natDegree + 1), R.coeff i * z ^ i := by
      intro z; rw [Polynomial.eval_eq_sum_range]
    rw [hexpand (a + b), hexpand a, hexpand b, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun i _ => ?_)
    by_cases hi : Even i
    · rw [heven i hi]; simp
    · rw [Nat.not_even_iff_odd] at hi
      rcases hi with ⟨j, rfl⟩
      have : R.coeff (2 * j + 1) * (a + b) ^ (2 * j + 1) - R.coeff (2 * j + 1) * a ^ (2 * j + 1) -
          R.coeff (2 * j + 1) * b ^ (2 * j + 1) =
          R.coeff (2 * j + 1) * ((a + b) ^ (2 * j + 1) - a ^ (2 * j + 1) - b ^ (2 * j + 1)) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right (odd_pow_sub_dvd j a b) _
  · have hexpand : ∀ z : ℤ, R.eval z = ∑ i ∈ Finset.range (R.natDegree + 1), R.coeff i * z ^ i := by
      intro z; rw [Polynomial.eval_eq_sum_range]
    rw [hexpand (4 * M), hexpand (3 * M), hexpand M, hexpand (2 * M)]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun i _ => ?_)
    by_cases hi : Even i
    · rw [heven i hi]; simp
    · by_cases hi1 : i = 1
      · subst hi1; have : R.coeff 1 * (4 * M) ^ 1 - R.coeff 1 * (3 * M) ^ 1 - R.coeff 1 * M ^ 1 -
            6 * (R.coeff 1 * (2 * M) ^ 1 - R.coeff 1 * M ^ 1 - R.coeff 1 * M ^ 1) = 0 := by ring
        rw [this]; exact dvd_zero _
      · by_cases hi3 : i = 3
        · subst hi3; have : R.coeff 3 * (4 * M) ^ 3 - R.coeff 3 * (3 * M) ^ 3 - R.coeff 3 * M ^ 3 -
              6 * (R.coeff 3 * (2 * M) ^ 3 - R.coeff 3 * M ^ 3 - R.coeff 3 * M ^ 3) = 0 := by ring
          rw [this]; exact dvd_zero _
        · have hi5 : 5 ≤ i := by
            rw [Nat.not_even_iff_odd] at hi; rcases hi with ⟨j, rfl⟩; omega
          have hdvd : M ^ 5 ∣ M ^ i := pow_dvd_pow M hi5
          have h4 : (4 * M) ^ i = 4 ^ i * M ^ i := mul_pow 4 M i
          have h3 : (3 * M) ^ i = 3 ^ i * M ^ i := mul_pow 3 M i
          have h2 : (2 * M) ^ i = 2 ^ i * M ^ i := mul_pow 2 M i
          rw [h4, h3, h2]
          have hfac : R.coeff i * (4 ^ i * M ^ i) - R.coeff i * (3 ^ i * M ^ i) - R.coeff i * M ^ i -
              6 * (R.coeff i * (2 ^ i * M ^ i) - R.coeff i * M ^ i - R.coeff i * M ^ i) =
              M ^ i * (R.coeff i * (4 ^ i - 3 ^ i - 1 - 6 * (2 ^ i - 2))) := by ring
          rw [hfac]
          exact dvd_mul_of_dvd_left hdvd _

-- ============================================================
-- Part 3D: Truncated p-adic logarithm on ℚ via Polynomial.derivative
-- ============================================================

private def truncLog (M : ℕ) (u : ℚ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 M, (-1 : ℚ) ^ (k - 1) * (u - 1) ^ k / (k : ℚ)

private noncomputable def truncLogPoly (M : ℕ) (q : Polynomial ℚ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Icc 1 M, Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * q ^ k

private lemma truncLogPoly_eval (M : ℕ) (q : Polynomial ℚ) (t : ℚ) :
    (truncLogPoly M q).eval t = truncLog M (1 + q.eval t) := by
  unfold truncLogPoly truncLog
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, add_sub_cancel_left]
  ring

private lemma truncLogPoly_deriv (M : ℕ) (q : Polynomial ℚ) :
    (1 + q) * Polynomial.derivative (truncLogPoly M q) =
      Polynomial.derivative q * (1 - (-q) ^ M) := by
  unfold truncLogPoly
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 M,
      Polynomial.derivative (Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * q ^ k) =
      Polynomial.derivative q * (-q) ^ (k - 1) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hC : Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * Polynomial.C (k : ℚ) =
        Polynomial.C ((-1 : ℚ) ^ (k - 1)) := by
      rw [← Polynomial.C_mul, div_mul_cancel₀ _ hk0]
    have hneg_pow : (-q) ^ (k - 1) = (-1 : Polynomial ℚ) ^ (k - 1) * q ^ (k - 1) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hneg_pow]
    calc Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (Polynomial.C (k : ℚ) * q ^ (k - 1) * Polynomial.derivative q)
        = (Polynomial.C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * Polynomial.C (k : ℚ)) *
          (q ^ (k - 1) * Polynomial.derivative q) := by ring
      _ = Polynomial.C ((-1 : ℚ) ^ (k - 1)) * (q ^ (k - 1) * Polynomial.derivative q) := by rw [hC]
      _ = Polynomial.derivative q * ((-1 : Polynomial ℚ) ^ (k - 1) * q ^ (k - 1)) := by
          simp only [Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hreindex : ∑ k ∈ Finset.Icc 1 M, (-q) ^ (k - 1) = ∑ j ∈ Finset.range M, (-q) ^ j := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
    · intro j hj; refine ⟨j + 1, ?_, by omega⟩; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · intro k _; rfl
  rw [hreindex]
  have hgeom : (∑ j ∈ Finset.range M, (-q) ^ j) * (1 - (-q)) = 1 - (-q) ^ M := by
    have h := geom_sum_mul (-q) M
    have h1 : (-q) - 1 = -(1 - (-q)) := by ring
    have h2 : (-q) ^ M - 1 = -(1 - (-q) ^ M) := by ring
    rw [h1, h2] at h
    linear_combination -h
  calc (1 + q) * (Polynomial.derivative q * ∑ j ∈ Finset.range M, (-q) ^ j)
      = Polynomial.derivative q * ((∑ j ∈ Finset.range M, (-q) ^ j) * (1 - (-q))) := by ring
    _ = Polynomial.derivative q * (1 - (-q) ^ M) := by rw [hgeom]

private lemma qxy_pow_eq (x y : ℚ) (k : ℕ) :
    (Polynomial.C (x + y) * Polynomial.X + Polynomial.C (x * y) * Polynomial.X ^ 2) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((Nat.choose k j : ℚ) * (x + y) ^ (k - j) * (x * y) ^ j) *
          Polynomial.X ^ (k + j) := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  have hexp : (Polynomial.X : Polynomial ℚ) ^ (2 * j) * Polynomial.X ^ (k - j) =
      Polynomial.X ^ (k + j) := by
    rw [← pow_add]; congr 1; omega
  rw [mul_pow, mul_pow, ← pow_mul, ← Polynomial.C_pow, ← Polynomial.C_pow]
  have hC : (Nat.choose k j : Polynomial ℚ) = Polynomial.C (Nat.choose k j : ℚ) := by simp
  rw [hC]
  calc Polynomial.C ((x * y) ^ j) * Polynomial.X ^ (2 * j) *
        (Polynomial.C ((x + y) ^ (k - j)) * Polynomial.X ^ (k - j)) * Polynomial.C (k.choose j : ℚ)
      = (Polynomial.C (k.choose j : ℚ) * Polynomial.C ((x + y) ^ (k - j)) *
          Polynomial.C ((x * y) ^ j)) * (Polynomial.X ^ (2 * j) * Polynomial.X ^ (k - j)) := by ring
    _ = Polynomial.C ((k.choose j : ℚ) * (x + y) ^ (k - j) * (x * y) ^ j) *
        Polynomial.X ^ (k + j) := by rw [← Polynomial.C_mul, ← Polynomial.C_mul, hexp]

private lemma truncLog_add_padicGe {p M : ℕ} {u v : ℚ} (hp : Nat.Prime p)
    (hu : padicGe p 2 (u - 1)) (hv : padicGe p 2 (v - 1)) :
    padicGe p M (truncLog M (u * v) - truncLog M u - truncLog M v) := by
  set x := u - 1
  set y := v - 1
  have hu_eq : u = 1 + x := by simp [x]
  have hv_eq : v = 1 + y := by simp [y]
  set qx : Polynomial ℚ := Polynomial.C x * Polynomial.X
  set qy : Polynomial ℚ := Polynomial.C y * Polynomial.X
  set qxy : Polynomial ℚ := Polynomial.C (x + y) * Polynomial.X + Polynomial.C (x * y) * Polynomial.X ^ 2
  have h1q : 1 + qxy = (1 + qx) * (1 + qy) := by
    simp only [qx, qy, qxy, Polynomial.C_add, Polynomial.C_mul]; ring
  set P : Polynomial ℚ := truncLogPoly M qxy - truncLogPoly M qx - truncLogPoly M qy
  have hPeval : P.eval 1 = truncLog M (u * v) - truncLog M u - truncLog M v := by
    simp only [P, Polynomial.eval_sub, truncLogPoly_eval]
    have hx1 : 1 + qx.eval 1 = u := by simp [qx, hu_eq]
    have hy1 : 1 + qy.eval 1 = v := by simp [qy, hv_eq]
    have hxy1 : 1 + qxy.eval 1 = u * v := by
      have := congrArg (Polynomial.eval (1 : ℚ)) h1q
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul] at this
      rw [this, hx1, hy1]
    rw [hx1, hy1, hxy1]
  -- Show (1 + qx) * (1 + qy) * P' is divisible by X^M
  have hderiv : (1 + qx) * (1 + qy) * Polynomial.derivative P =
      -Polynomial.derivative qxy * (-qxy) ^ M +
      Polynomial.derivative qx * (1 + qy) * (-qx) ^ M +
      Polynomial.derivative qy * (1 + qx) * (-qy) ^ M := by
    have hdP : Polynomial.derivative P =
        Polynomial.derivative (truncLogPoly M qxy) -
        Polynomial.derivative (truncLogPoly M qx) -
        Polynomial.derivative (truncLogPoly M qy) := by
      simp only [P, map_sub]
    have hdqxy : Polynomial.derivative qxy =
        Polynomial.derivative qx * (1 + qy) + (1 + qx) * Polynomial.derivative qy := by
      have := congrArg Polynomial.derivative h1q
      simp only [map_add, Polynomial.derivative_one, zero_add, Polynomial.derivative_mul] at this
      exact this
    have h1 := truncLogPoly_deriv M qxy
    have h2 := truncLogPoly_deriv M qx
    have h3 := truncLogPoly_deriv M qy
    rw [h1q] at h1
    calc (1 + qx) * (1 + qy) * Polynomial.derivative P
        = (1 + qx) * (1 + qy) * Polynomial.derivative (truncLogPoly M qxy) -
          (1 + qy) * ((1 + qx) * Polynomial.derivative (truncLogPoly M qx)) -
          (1 + qx) * ((1 + qy) * Polynomial.derivative (truncLogPoly M qy)) := by rw [hdP]; ring
      _ = Polynomial.derivative qxy * (1 - (-qxy) ^ M) -
          (1 + qy) * (Polynomial.derivative qx * (1 - (-qx) ^ M)) -
          (1 + qx) * (Polynomial.derivative qy * (1 - (-qy) ^ M)) := by rw [h1, h2, h3]
      _ = -Polynomial.derivative qxy * (-qxy) ^ M +
          Polynomial.derivative qx * (1 + qy) * (-qx) ^ M +
          Polynomial.derivative qy * (1 + qx) * (-qy) ^ M := by rw [hdqxy]; ring
  have hXdvd_deriv : (Polynomial.X : Polynomial ℚ) ^ M ∣ ((1 + qx) * (1 + qy) * Polynomial.derivative P) := by
    rw [hderiv]
    have hdx : Polynomial.X ∣ -qx := ⟨-Polynomial.C x, by simp only [qx]; ring⟩
    have hdy : Polynomial.X ∣ -qy := ⟨-Polynomial.C y, by simp only [qy]; ring⟩
    have hdxy : Polynomial.X ∣ -qxy :=
      ⟨-(Polynomial.C (x + y) + Polynomial.C (x * y) * Polynomial.X), by simp [qxy]; ring⟩
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdxy M) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdx M) _))
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdy M) _)
  -- Hence (Polynomial.derivative P).coeff d = 0 for all d < M
  have hP'_zero : ∀ d < M, (Polynomial.derivative P).coeff d = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hdM
      have hcoeff0 : (((1 + qx) * (1 + qy)) * Polynomial.derivative P).coeff d = 0 := by
        rcases hXdvd_deriv with ⟨R, hR⟩
        rw [hR, mul_comm, Polynomial.coeff_mul_X_pow']
        simp [Nat.not_le.mpr hdM]
      rw [Polynomial.coeff_mul] at hcoeff0
      rw [Finset.sum_eq_single (0, d)] at hcoeff0
      · have hc0 : ((1 + qx) * (1 + qy)).coeff 0 = 1 := by
          simp [qx, qy]
        rw [hc0, one_mul] at hcoeff0
        exact hcoeff0
      · intro ij hij hne
        rw [HasAntidiagonal.mem_antidiagonal] at hij
        have hj : ij.2 < d := by
          by_contra hge; push Not at hge
          have hi0 : ij.1 = 0 := by omega
          have hjd : ij.2 = d := by omega
          exact hne (Prod.ext hi0 hjd)
        rw [ih ij.2 hj (by omega), mul_zero]
      · intro hnot
        exfalso; apply hnot; rw [HasAntidiagonal.mem_antidiagonal]; simp

  -- Hence P.coeff d = 0 for all d <= M
  have hP_zero : ∀ d ≤ M, P.coeff d = 0 := by
    intro d hd
    cases d with
    | zero =>
      have h0 : P.eval 0 = 0 := by
        simp only [P, Polynomial.eval_sub, truncLogPoly_eval, qx, qy, qxy]
        have htl1 : truncLog M 1 = 0 := by
          unfold truncLog
          refine Finset.sum_eq_zero (fun k hk => ?_)
          simp only [Finset.mem_Icc] at hk
          rw [sub_self, zero_pow (by omega)]; simp
        simp [htl1]
      rwa [← Polynomial.coeff_zero_eq_eval_zero] at h0
    | succ d =>
      have h := hP'_zero d (by omega)
      rw [Polynomial.coeff_derivative] at h
      have hd0 : ((d : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h).resolve_right hd0
  -- For d > M, P.coeff d = (truncLogPoly M qxy).coeff d
  have hdeg_qx : (truncLogPoly M qx).natDegree ≤ M := by
    unfold truncLogPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
    simp only [Finset.mem_Icc] at hk
    calc (Polynomial.C ((-1 : ℚ) ^ (k - 1) / ↑k) * qx ^ k).natDegree
        ≤ (qx ^ k).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ k * qx.natDegree := Polynomial.natDegree_pow_le
      _ ≤ k * 1 := Nat.mul_le_mul_left k (by
          calc qx.natDegree ≤ (Polynomial.X : Polynomial ℚ).natDegree := Polynomial.natDegree_C_mul_le _ _
            _ = 1 := Polynomial.natDegree_X)
      _ ≤ M := by omega
  have hdeg_qy : (truncLogPoly M qy).natDegree ≤ M := by
    unfold truncLogPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
    simp only [Finset.mem_Icc] at hk
    calc (Polynomial.C ((-1 : ℚ) ^ (k - 1) / ↑k) * qy ^ k).natDegree
        ≤ (qy ^ k).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ k * qy.natDegree := Polynomial.natDegree_pow_le
      _ ≤ k * 1 := Nat.mul_le_mul_left k (by
          calc qy.natDegree ≤ (Polynomial.X : Polynomial ℚ).natDegree := Polynomial.natDegree_C_mul_le _ _
            _ = 1 := Polynomial.natDegree_X)
      _ ≤ M := by omega
  rw [← hPeval, Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one]
  refine padicGe_sum hp _ _ (fun d _ => ?_)
  by_cases hd : d ≤ M
  · rw [hP_zero d hd]; exact padicGe_zero p M
  · push Not at hd
    have hcoeff : P.coeff d = (truncLogPoly M qxy).coeff d := by
      simp only [P, Polynomial.coeff_sub]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (truncLogPoly M qx).natDegree < d),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (truncLogPoly M qy).natDegree < d)]
      ring
    rw [hcoeff]
    unfold truncLogPoly
    rw [Polynomial.finsetSum_coeff]
    refine padicGe_sum hp _ _ (fun k hk => ?_)
    simp only [Finset.mem_Icc] at hk
    rw [Polynomial.coeff_C_mul]
    have hqxy_pow : qxy ^ k = ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((Nat.choose k j : ℚ) * (x + y) ^ (k - j) * (x * y) ^ j) *
          Polynomial.X ^ (k + j) := qxy_pow_eq x y k
    rw [hqxy_pow, Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine padicGe_sum hp _ _ (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hkj
    · have hxy_add : padicGe p 2 (x + y) := padicGe_add hu hv hp
      have hxy_mul : padicGe p 4 (x * y) := padicGe_mul hu hv
      have hpow1 : padicGe p ((k - j) * 2) ((x + y) ^ (k - j)) := padicGe_pow hxy_add (k - j)
      have hpow2 : padicGe p (j * 4) ((x * y) ^ j) := padicGe_pow hxy_mul j
      have hprod : padicGe p ((k - j) * 2 + j * 4) ((x + y) ^ (k - j) * (x * y) ^ j) :=
        padicGe_mul hpow1 hpow2
      have hexp_eq : (k - j) * 2 + j * 4 = 2 * d := by omega
      rw [hexp_eq] at hprod
      have hnum : padicGe p (2 * d) ((-1 : ℚ) ^ (k - 1) * ((Nat.choose k j : ℚ) *
          (x + y) ^ (k - j) * (x * y) ^ j)) := by
        have hc : padicGe p 0 ((-1 : ℚ) ^ (k - 1) * (Nat.choose k j : ℚ)) := by
          have : (-1 : ℚ) ^ (k - 1) * (Nat.choose k j : ℚ) =
              ((((-1 : ℤ) ^ (k - 1) * (Nat.choose k j : ℤ)) : ℤ) : ℚ) := by push_cast; rfl
          rw [this]; exact padicGe_int_zero p _
        have hm := padicGe_mul hc hprod
        rw [zero_add] at hm
        convert hm using 1; ring
      have hv_lt : padicValNat p k < k := padicValNat_lt_self hp hk.1
      have hle : M + padicValNat p k ≤ 2 * d := by omega
      have hdiv := padicGe_div_nat hp (by omega : 0 < k) hnum hle
      convert hdiv using 1; ring
    · rw [mul_zero]; exact padicGe_zero p M

private lemma padicGe_mul_sub_one {p e : ℕ} {u v : ℚ} (hp : Nat.Prime p)
    (hu : padicGe p e (u - 1)) (hv : padicGe p e (v - 1)) :
    padicGe p e (u * v - 1) := by
  have hid : u * v - 1 = (u - 1) * (v - 1) + (u - 1) + (v - 1) := by ring
  rw [hid]
  exact padicGe_add (padicGe_add (padicGe_mono (padicGe_mul hu hv) (by omega)) hu hp) hv hp

private lemma padicGe_prod_sub_one {ι : Type*} {p e : ℕ} (hp : Nat.Prime p)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, padicGe p e (f i - 1)) :
    padicGe p e ((∏ i ∈ s, f i) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicGe_zero]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact padicGe_mul_sub_one hp (hf x (Finset.mem_insert_self x s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma truncLog_prod_padicGe {ι : Type*} {p M : ℕ} (hp : Nat.Prime p)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, padicGe p 2 (f i - 1)) :
    padicGe p M (truncLog M (∏ i ∈ s, f i) - ∑ i ∈ s, truncLog M (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, sub_zero, truncLog, sub_self]
    have : ∀ k ∈ Finset.Icc 1 M, (-1 : ℚ) ^ (k - 1) * (0 : ℚ) ^ k / (k : ℚ) = 0 := by
      intro k hk; simp only [Finset.mem_Icc] at hk; rw [zero_pow (by omega)]; simp
    rw [Finset.sum_eq_zero this]
    exact padicGe_zero p M
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hfx : padicGe p 2 (f x - 1) := hf x (Finset.mem_insert_self x s)
    have hfs : padicGe p 2 ((∏ i ∈ s, f i) - 1) :=
      padicGe_prod_sub_one hp s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := truncLog_add_padicGe (M := M) hp hfx hfs
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hid : truncLog M (f x * ∏ i ∈ s, f i) - (truncLog M (f x) + ∑ i ∈ s, truncLog M (f i)) =
        (truncLog M (f x * ∏ i ∈ s, f i) - truncLog M (f x) - truncLog M (∏ i ∈ s, f i)) +
        (truncLog M (∏ i ∈ s, f i) - ∑ i ∈ s, truncLog M (f i)) := by ring
    rw [hid]
    exact padicGe_add hadd hih hp

private lemma padicGe_of_truncLog {p M N : ℕ} {u : ℚ} (hp : Nat.Prime p)
    (hu2 : padicGe p 2 (u - 1)) (hlog : padicGe p N (truncLog M u)) (hNM : N ≤ M) :
    padicGe p N (u - 1) := by
  suffices ∀ d, d ≤ N → padicGe p d (u - 1) from this N le_rfl
  intro d hdN
  induction d with
  | zero => exact padicGe_mono hu2 (by omega)
  | succ d ih =>
    by_cases hd2 : d + 1 ≤ 2
    · exact padicGe_mono hu2 hd2
    · have hd_ge2 : 2 ≤ d := by omega
      have ih' : padicGe p d (u - 1) := ih (by omega)
      have hM1 : 1 ≤ M := by omega
      have hsplit : truncLog M u = (u - 1) +
          ∑ k ∈ Finset.Icc 2 M, (-1 : ℚ) ^ (k - 1) * (u - 1) ^ k / (k : ℚ) := by
        unfold truncLog
        have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        simp
      have htail : padicGe p (d + 1)
          (∑ k ∈ Finset.Icc 2 M, (-1 : ℚ) ^ (k - 1) * (u - 1) ^ k / (k : ℚ)) := by
        refine padicGe_sum hp _ _ (fun k hk => ?_)
        simp only [Finset.mem_Icc] at hk
        have hpow : padicGe p (k * d) ((u - 1) ^ k) := padicGe_pow ih' k
        have hsign : padicGe p (k * d) ((-1 : ℚ) ^ (k - 1) * (u - 1) ^ k) := by
          have hs : padicGe p 0 ((-1 : ℚ) ^ (k - 1)) := by
            have : (-1 : ℚ) ^ (k - 1) = (((-1 : ℤ) ^ (k - 1) : ℤ) : ℚ) := by push_cast; rfl
            rw [this]; exact padicGe_int_zero p _
          simpa using padicGe_mul hs hpow
        have hv : padicValNat p k < k := padicValNat_lt_self hp (by omega)
        have hle : d + 1 + padicValNat p k ≤ k * d := by
          have h1 : 2 * (k - 1) ≤ (k - 1) * d := by rw [mul_comm 2]; exact Nat.mul_le_mul_left (k - 1) hd_ge2
          have h2 : k * d = d + (k - 1) * d := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.add_mul, one_mul, add_comm]
          omega
        exact padicGe_div_nat hp (by omega : 0 < k) hsign hle
      have hlog_d1 : padicGe p (d + 1) (truncLog M u) := padicGe_mono hlog hdN
      have heq : u - 1 = truncLog M u -
          ∑ k ∈ Finset.Icc 2 M, (-1 : ℚ) ^ (k - 1) * (u - 1) ^ k / (k : ℚ) := by linarith
      rw [heq]
      exact padicGe_sub hlog_d1 htail hp

-- ============================================================
-- Part 3E: Kazandzidis's congruence & s_div_dvd & main theorem
-- ============================================================

private lemma prod_Icc_pair_half (p m : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (∏ t ∈ Finset.Icc 1 (p - 1), ((m * p + t : ℕ) : ℚ)) =
      ((p - 1).factorial : ℚ) *
        ∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
          (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  set h := (p - 1) / 2
  have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hfact : ((p - 1).factorial : ℚ) = ∏ t ∈ Finset.Icc 1 h, ((t * (p - t) : ℕ) : ℚ) := by
    rw [← prod_Icc_id_eq_fact (p - 1), Nat.cast_prod, hsplit, Finset.prod_union hdisj]
    have hrev : ∏ t ∈ Finset.Icc (h + 1) (p - 1), (t : ℚ) =
        ∏ t ∈ Finset.Icc 1 h, ((p - t : ℕ) : ℚ) := by
      symm
      refine Finset.prod_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro t1 ht1 t2 ht2 heq; simp only [Finset.mem_Icc] at ht1 ht2; omega
      · intro t ht; refine ⟨p - t, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at ht ⊢; omega)
      · intro t _; rfl
    rw [hrev, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun t _ => by push_cast; rfl)
  change (∏ t ∈ Finset.Icc 1 (p - 1), ((m * p + t : ℕ) : ℚ)) =
    ((p - 1).factorial : ℚ) *
      ∏ t ∈ Finset.Icc 1 h,
        (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ))
  rw [hfact, ← Finset.prod_mul_distrib, hsplit, Finset.prod_union hdisj]
  have hrev2 : ∏ t ∈ Finset.Icc (h + 1) (p - 1), ((m * p + t : ℕ) : ℚ) =
      ∏ t ∈ Finset.Icc 1 h, ((m * p + (p - t) : ℕ) : ℚ) := by
    symm
    refine Finset.prod_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t1 ht1 t2 ht2 heq; simp only [Finset.mem_Icc] at ht1 ht2; omega
    · intro t ht; refine ⟨p - t, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at ht ⊢; omega)
    · intro t _; rfl
  rw [hrev2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun t ht => ?_)
  simp only [Finset.mem_Icc] at ht
  have htn : ((t * (p - t) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hpt : ((p - t : ℕ) : ℚ) = (p : ℚ) - (t : ℚ) := by
    rw [Nat.cast_sub (by omega)]
  rw [mul_add, mul_one, mul_div_cancel₀ _ htn]
  push_cast
  rw [hpt]
  ring

private lemma choose_mul_p_ratio (p a b : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    let H : ℕ → ℚ := fun n =>
      ∏ m ∈ Finset.range n, ∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ))
    (Nat.choose ((a + b) * p) (b * p) : ℚ) * H b =
      (Nat.choose (a + b) b : ℚ) * (H (a + b) / H a) := by
  intro H
  have hH_pos : ∀ n, 0 < H n := by
    intro n
    refine Finset.prod_pos (fun m _ => Finset.prod_pos (fun t ht => ?_))
    simp only [Finset.mem_Icc] at ht
    have hden : (0 : ℚ) < ((t * (p - t) : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hnum : (0 : ℚ) ≤ (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ) := by
      positivity
    linarith
  have hHa_ne : H a ≠ 0 := ne_of_gt (hH_pos a)
  -- Express ∏_{u=1}^{b*p} (a*p + u) and (b*p)! via H
  have hsplit_prod : ∀ (M K : ℕ),
      (∏ u ∈ Finset.Icc 1 (K * p), ((M * p + u : ℕ) : ℚ)) =
        (p : ℚ) ^ K * (∏ i ∈ Finset.Icc 1 K, ((M + i : ℕ) : ℚ)) *
        ((p - 1).factorial : ℚ) ^ K * (H (M + K) / H M) := by
    intro M K
    have hsplit := prod_Icc_split_dvd p K 0 hp.pos hp.pos (fun u => M * p + u)
    simp only [add_zero] at hsplit
    have hcast := congrArg (fun x : ℕ => (x : ℚ)) hsplit
    simp only [Nat.cast_mul, Nat.cast_prod] at hcast
    rw [hcast]
    have h1 : ∏ i ∈ Finset.Icc 1 K, ((M * p + i * p : ℕ) : ℚ) =
        (p : ℚ) ^ K * ∏ i ∈ Finset.Icc 1 K, ((M + i : ℕ) : ℚ) := by
      have : ∀ i ∈ Finset.Icc 1 K, ((M * p + i * p : ℕ) : ℚ) = (p : ℚ) * ((M + i : ℕ) : ℚ) := by
        intro i _; push_cast; ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
      simp
    have h2 : ∏ u ∈ (Finset.Icc 1 (K * p)).filter (fun u => ¬ p ∣ u), ((M * p + u : ℕ) : ℚ) =
        ((p - 1).factorial : ℚ) ^ K * (H (M + K) / H M) := by
      have hH_quot : H (M + K) / H M =
          ∏ k ∈ Finset.range K, ∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
            (1 + (p : ℚ) ^ 2 * (((M + k) * (M + k + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)) := by
        rw [div_eq_iff (ne_of_gt (hH_pos M))]
        simp only [H]
        rw [Finset.prod_range_add, mul_comm]
      have hconst : ((p - 1).factorial : ℚ) ^ K = ∏ _k ∈ Finset.range K, ((p - 1).factorial : ℚ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hH_quot, hconst, ← Finset.prod_mul_distrib]
      have hpair : ∀ k ∈ Finset.range K,
          ((p - 1).factorial : ℚ) *
            ∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
              (1 + (p : ℚ) ^ 2 * (((M + k) * (M + k + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)) =
          ∏ t ∈ Finset.Icc 1 (p - 1), (((M + k) * p + t : ℕ) : ℚ) := by
        intro k _
        exact (prod_Icc_pair_half p (M + k) hp hp5).symm
      rw [Finset.prod_congr rfl hpair, ← Finset.prod_product']
      symm
      refine Finset.prod_bij (fun kt _ => kt.1 * p + kt.2) ?_ ?_ ?_ ?_
      · intro ⟨k, t⟩ hkt
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc, Finset.mem_filter] at hkt ⊢
        refine ⟨⟨by nlinarith, ?_⟩, ?_⟩
        · have h1 : (k + 1) * p ≤ K * p := Nat.mul_le_mul_right p hkt.1
          have h2 : t ≤ p := by omega
          nlinarith
        · intro hd
          have htd := (Nat.dvd_add_right (dvd_mul_left p k)).mp hd
          have := Nat.le_of_dvd (by omega) htd; omega
      · intro ⟨k1, t1⟩ h1 ⟨k2, t2⟩ h2 heq
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at h1 h2
        have hk : k1 = k2 := by
          have d1 : (k1 * p + t1) / p = k1 := by
            rw [mul_comm k1 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
          have d2 : (k2 * p + t2) / p = k2 := by
            rw [mul_comm k2 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
          rw [← d1, ← d2, heq]
        subst hk
        have ht : t1 = t2 := Nat.add_left_cancel heq
        subst ht; rfl
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_Icc] at hu
        have hmod_pos : 1 ≤ u % p := by
          by_contra h0; push Not at h0
          have h0' : u % p = 0 := by omega
          exact hu.2 (Nat.dvd_of_mod_eq_zero h0')
        refine ⟨(u / p, u % p), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
          refine ⟨?_, hmod_pos, by have := Nat.mod_lt u hp.pos; omega⟩
          rw [Nat.div_lt_iff_lt_mul hp.pos]
          by_contra hge; push Not at hge
          have heq : u = K * p := by omega
          exact hu.2 (by rw [heq]; exact dvd_mul_left p K)
        · rw [mul_comm]; exact Nat.div_add_mod u p
      · intro ⟨k, t⟩ _
        congr 1; ring
    rw [h1, h2]; ring
  have hnum := hsplit_prod a b
  have hden := hsplit_prod 0 b
  simp only [zero_mul, zero_add] at hden
  have hH0 : H 0 = 1 := by simp [H]
  rw [hH0, div_one] at hden
  have hnum_lhs : ∏ u ∈ Finset.Icc 1 (b * p), ((a * p + u : ℕ) : ℚ) =
      (Nat.choose ((a + b) * p) (b * p) : ℚ) * ((b * p).factorial : ℚ) := by
    have := prod_Icc_add_eq_choose_mul_fact (a * p) (b * p)
    have h1 : a * p + b * p = (a + b) * p := by ring
    rw [h1] at this
    exact_mod_cast this
  have hden_lhs : ∏ u ∈ Finset.Icc 1 (b * p), (u : ℚ) = ((b * p).factorial : ℚ) := by
    rw [← Nat.cast_prod, prod_Icc_id_eq_fact]
  have hnum_mid : ∏ i ∈ Finset.Icc 1 b, ((a + i : ℕ) : ℚ) =
      (Nat.choose (a + b) b : ℚ) * (b.factorial : ℚ) := by
    exact_mod_cast prod_Icc_add_eq_choose_mul_fact a b
  have hden_mid : ∏ i ∈ Finset.Icc 1 b, (i : ℚ) = (b.factorial : ℚ) := by
    rw [← Nat.cast_prod, prod_Icc_id_eq_fact]
  rw [hnum_lhs, hnum_mid] at hnum
  rw [hden_lhs, hden_mid] at hden
  have hC_ne : (p : ℚ) ^ b * (b.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ b ≠ 0 := by
    positivity
  apply mul_right_cancel₀ hC_ne
  calc (Nat.choose ((a + b) * p) (b * p) : ℚ) * H b *
        ((p : ℚ) ^ b * (b.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ b)
      = (Nat.choose ((a + b) * p) (b * p) : ℚ) *
        ((p : ℚ) ^ b * (b.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ b * H b) := by ring
    _ = (Nat.choose ((a + b) * p) (b * p) : ℚ) * ((b * p).factorial : ℚ) := by rw [← hden]
    _ = (p : ℚ) ^ b * ((Nat.choose (a + b) b : ℚ) * (b.factorial : ℚ)) *
        ((p - 1).factorial : ℚ) ^ b * (H (a + b) / H a) := hnum
    _ = (Nat.choose (a + b) b : ℚ) * (H (a + b) / H a) *
        ((p : ℚ) ^ b * (b.factorial : ℚ) * ((p - 1).factorial : ℚ) ^ b) := by ring


-- ============================================================
-- Part 3: Kazandzidis ratio lemmas (general, approx, and R4 - 6*R2)
-- ============================================================

private lemma psum1_formula (n : ℕ) :
    (3 : ℚ) * ∑ m ∈ Finset.range n, ((m * (m + 1) : ℕ) : ℚ) =
      (n : ℚ) ^ 3 - (n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma psum2_formula (n : ℕ) :
    (15 : ℚ) * ∑ m ∈ Finset.range n, ((m * (m + 1) : ℕ) : ℚ) ^ 2 =
      3 * (n : ℚ) ^ 5 - 5 * (n : ℚ) ^ 3 + 2 * (n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma padicGe_S_k (p k : ℕ) (hp : Nat.Prime p) :
    padicGe p 0 (∑ t ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) ^ k) := by
  refine padicGe_sum hp _ _ (fun t ht => ?_)
  simp only [Finset.mem_Icc] at ht
  have hcop : Nat.Coprime ((t * (p - t)) ^ k) p := by
    apply Nat.Coprime.pow_left
    have h1 : Nat.Coprime t p :=
      (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
    have h2 : Nat.Coprime (p - t) p :=
      (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
    exact h1.mul_left h2
  exact ⟨1, (t * (p - t)) ^ k, hcop, by push_cast; simp⟩

private lemma k_val_bound_4 (p k : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hk : 3 ≤ k) :
    4 + padicValNat p k + padicValNat p (2 * k + 1).factorial ≤ 2 * k := by
  have hfb := padicValNat_factorial_bound (m := 2 * k + 1) hp hp5
  have h4v : 4 * padicValNat p k ≤ k := by
    have hpow : 5 ^ padicValNat p k ≤ k := by
      calc 5 ^ padicValNat p k ≤ p ^ padicValNat p k := Nat.pow_le_pow_left hp5 _
        _ ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hlin : ∀ v : ℕ, 4 * v ≤ 5 ^ v := by
      intro v
      induction v with
      | zero => simp
      | succ v ih => have h1 : 1 ≤ 5 ^ v := Nat.one_le_pow _ _ (by omega); rw [pow_succ]; omega
    exact le_trans (hlin _) hpow
  by_cases hk3 : k = 3
  · subst hk3
    have hv3 : padicValNat p 3 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    omega
  · omega

private lemma truncLog_sub_self_padicGe {p M e : ℕ} {u : ℚ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hM : 1 ≤ M) (he : 2 ≤ e) (hu : padicGe p e (u - 1)) :
    padicGe p (2 * e) (truncLog M u - (u - 1)) := by
  have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1_not : (1 : ℕ) ∉ Finset.Icc 2 M := by simp
  have heq : truncLog M u - (u - 1) =
      ∑ k ∈ Finset.Icc 2 M, (-1 : ℚ) ^ (k - 1) * (u - 1) ^ k / (k : ℚ) := by
    simp only [truncLog, hsplit, Finset.sum_insert h1_not]
    simp
  rw [heq]
  refine padicGe_sum hp _ _ (fun k hk => ?_)
  simp only [Finset.mem_Icc] at hk
  have hpow := padicGe_pow hu k
  have hnum : padicGe p (k * e) ((-1 : ℚ) ^ (k - 1) * (u - 1) ^ k) := by
    have hneg : padicGe p 0 ((-1 : ℚ) ^ (k - 1)) :=
      ⟨(-1 : ℤ) ^ (k - 1), 1, Nat.coprime_one_left p, by push_cast; simp⟩
    have hm := padicGe_mul hneg hpow
    rwa [zero_add] at hm
  have hvk : padicValNat p k ≤ (k - 2) * e := by
    by_cases hk2 : k = 2
    · subst hk2
      have : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
      omega
    · by_cases hk3 : k = 3
      · subst hk3
        have : padicValNat p 3 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega)
        omega
      · by_cases hk4 : k = 4
        · subst hk4
          have : padicValNat p 4 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega)
          omega
        · have hlt : padicValNat p k < k := padicValNat_lt_self hp (by omega)
          have h5 : 5 ≤ k := by omega
          have h2k : k ≤ 2 * (k - 2) := by omega
          have hmul : 2 * (k - 2) ≤ (k - 2) * e := by
            rw [mul_comm]; exact Nat.mul_le_mul_left (k - 2) he
          omega
  exact padicGe_div_nat hp (by omega : 0 < k) hnum (e2 := 2 * e) (by
    have : 2 * e + (k - 2) * e = k * e := by
      rw [← add_mul, Nat.add_sub_of_le hk.1]
    omega)

private lemma kazandzidis_truncLog_core (p a b M : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    let S : ℕ → ℚ := fun k =>
      ∑ t ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) ^ k
    let Psum : ℕ → ℕ → ℚ := fun k n =>
      ∑ m ∈ Finset.range n, ((m * (m + 1) : ℕ) : ℚ) ^ k
    let R : ℚ := (Nat.choose ((a + b) * p) (b * p) : ℚ) / (Nat.choose (a + b) b : ℚ)
    padicGe p 2 (R - 1) ∧
    padicGe p M (truncLog M R -
      ∑ k ∈ Finset.Icc 1 M, (-1 : ℚ) ^ (k - 1) / (k : ℚ) * (p : ℚ) ^ (2 * k) *
        S k * (Psum k (a + b) - Psum k a - Psum k b)) := by
  intro S Psum R
  set H : ℕ → ℚ := fun n =>
    ∏ m ∈ Finset.range n, ∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
      (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ))
  have hterm_ge2 : ∀ (m t : ℕ), t ∈ Finset.Icc 1 ((p - 1) / 2) →
      padicGe p 2 ((p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)) := by
    intro m t ht
    simp only [Finset.mem_Icc] at ht
    have hcop : Nat.Coprime (t * (p - t)) p := by
      have h1 : Nat.Coprime t p :=
        (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
      have h2 : Nat.Coprime (p - t) p :=
        (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
      exact h1.mul_left h2
    exact ⟨(m * (m + 1) : ℤ), t * (p - t), hcop, by push_cast; ring⟩
  have hH_ge2 : ∀ n : ℕ, padicGe p 2 (H n - 1) := by
    intro n
    refine padicGe_prod_sub_one hp (Finset.range n) _ (fun m _ => ?_)
    refine padicGe_prod_sub_one hp (Finset.Icc 1 ((p - 1) / 2)) _ (fun t ht => ?_)
    simpa [add_sub_cancel_left] using hterm_ge2 m t ht
  have hH_pos : ∀ n : ℕ, 0 < H n := by
    intro n
    refine Finset.prod_pos (fun m _ => Finset.prod_pos (fun t ht => ?_))
    simp only [Finset.mem_Icc] at ht
    have hden : (0 : ℚ) < ((t * (p - t) : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hnum : (0 : ℚ) ≤ (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ) := by positivity
    linarith
  have hC_pos : 0 < Nat.choose (a + b) b := Nat.choose_pos (by omega)
  have hC_ne : (Nat.choose (a + b) b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hC_pos)
  have hratio_eq : R * (H a * H b) = H (a + b) := by
    have h : (Nat.choose ((a + b) * p) (b * p) : ℚ) * H b =
        (Nat.choose (a + b) b : ℚ) * (H (a + b) / H a) := choose_mul_p_ratio p a b hp hp5
    have hHa_ne : H a ≠ 0 := ne_of_gt (hH_pos a)
    have hHb_ne : H b ≠ 0 := ne_of_gt (hH_pos b)
    simp only [R]
    have h1 : (Nat.choose ((a + b) * p) (b * p) : ℚ) * H b * H a =
        (Nat.choose (a + b) b : ℚ) * H (a + b) := by
      rw [h]; field_simp [hHa_ne]
    field_simp [hC_ne]
    linarith
  have hHab_ge2 : padicGe p 2 (H a * H b - 1) := padicGe_mul_sub_one hp (hH_ge2 a) (hH_ge2 b)
  have hR_ge2 : padicGe p 2 (R - 1) := by
    have hsub : (R - 1) * (H a * H b) = (H (a + b) - 1) - (H a * H b - 1) := by linarith
    have h1 : padicGe p 2 ((R - 1) * (H a * H b)) := by
      rw [hsub]; exact padicGe_sub (hH_ge2 (a + b)) hHab_ge2 hp
    rcases hHab_ge2 with ⟨na, da, hda_cop, hda_eq⟩
    have hda_ne : (da : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
      intro h0; subst h0; simp at hda_cop; omega)
    set num_u : ℤ := (da : ℤ) + (p : ℤ) ^ 2 * na
    have hHaHb_eq : H a * H b = (num_u : ℚ) / (da : ℚ) := by
      have : H a * H b = 1 + (H a * H b - 1) := by ring
      rw [this, hda_eq]; field_simp [hda_ne]; push_cast [num_u]; ring
    rcases h1 with ⟨n1, d1, hd1_cop, hd1_eq⟩
    have hHaHb_pos : 0 < H a * H b := mul_pos (hH_pos a) (hH_pos b)
    have hHaHb_ne : H a * H b ≠ 0 := ne_of_gt hHaHb_pos
    have hda_pos : (0 : ℚ) < (da : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by exact_mod_cast hda_ne))
    have hnum_u_pos : 0 < num_u := by
      have hq : (0 : ℚ) < (num_u : ℚ) := by
        have := mul_pos hHaHb_pos hda_pos
        rw [hHaHb_eq, div_mul_cancel₀ _ hda_ne] at this; exact this
      exact_mod_cast hq
    have hnum_u_ne : (num_u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hnum_u_pos)
    have hnum_u_cop : Nat.Coprime num_u.natAbs p := by
      refine (hp.coprime_iff_not_dvd.mpr (fun hd => ?_)).symm
      have hd_z : (p : ℤ) ∣ num_u := Int.natCast_dvd.mpr hd
      have hdp2 : (p : ℤ) ∣ (p : ℤ) ^ 2 * na := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      have hda_dvd : (p : ℤ) ∣ (da : ℤ) := by
        have : (da : ℤ) = num_u - (p : ℤ) ^ 2 * na := by simp [num_u]
        rw [this]; exact dvd_sub hd_z hdp2
      exact hp.not_dvd_one (Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hda_dvd) (dvd_refl p) |>
        fun h => hda_cop ▸ h)
    have hnatAbs : ((num_u.natAbs : ℕ) : ℚ) = (num_u : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hnum_u_pos)]
    refine ⟨n1 * (da : ℤ), d1 * num_u.natAbs, hd1_cop.mul_left hnum_u_cop, ?_⟩
    have hR_eq : R - 1 = ((R - 1) * (H a * H b)) / (H a * H b) := by
      rw [mul_div_cancel_right₀ _ hHaHb_ne]
    rw [hR_eq, hd1_eq, hHaHb_eq]
    have hd1_ne : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
      intro h0; subst h0; simp at hd1_cop; omega)
    push_cast
    rw [hnatAbs]
    field_simp [hda_ne, hd1_ne, hnum_u_ne]
  refine ⟨hR_ge2, ?_⟩
  have hlogR_diff : padicGe p M (truncLog M R - (truncLog M (H (a + b)) - truncLog M (H a) - truncLog M (H b))) := by
    have h1 := truncLog_add_padicGe (M := M) hp hR_ge2 hHab_ge2
    rw [hratio_eq] at h1
    have h2 := truncLog_add_padicGe (M := M) hp (hH_ge2 a) (hH_ge2 b)
    have h3 := padicGe_add h1 h2 hp
    have h4 := padicGe_neg h3
    convert h4 using 1; ring
  have hlogH : ∀ n : ℕ, padicGe p M (truncLog M (H n) -
      ∑ k ∈ Finset.Icc 1 M, (-1 : ℚ) ^ (k - 1) / (k : ℚ) * (p : ℚ) ^ (2 * k) * S k * Psum k n) := by
    intro n
    have houter := truncLog_prod_padicGe (M := M) hp (Finset.range n)
      (fun m => ∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)))
      (fun m _ => padicGe_prod_sub_one hp (Finset.Icc 1 ((p - 1) / 2)) _
        (fun t ht => by simpa [add_sub_cancel_left] using hterm_ge2 m t ht))
    have hinner : padicGe p M (∑ m ∈ Finset.range n,
        (truncLog M (∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
          (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ))) -
        ∑ t ∈ Finset.Icc 1 ((p - 1) / 2),
          truncLog M (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)))) := by
      refine padicGe_sum hp _ _ (fun m _ => ?_)
      exact truncLog_prod_padicGe (M := M) hp (Finset.Icc 1 ((p - 1) / 2)) _
        (fun t ht => by simpa [add_sub_cancel_left] using hterm_ge2 m t ht)
    have hcomb := padicGe_add houter hinner hp
    have hsum_eq : ∑ m ∈ Finset.range n, ∑ t ∈ Finset.Icc 1 ((p - 1) / 2),
        truncLog M (1 + (p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)) =
        ∑ k ∈ Finset.Icc 1 M, (-1 : ℚ) ^ (k - 1) / (k : ℚ) * (p : ℚ) ^ (2 * k) * S k * Psum k n := by
      simp only [truncLog, add_sub_cancel_left]
      rw [Finset.sum_comm]
      have h1 : ∀ t ∈ Finset.Icc 1 ((p - 1) / 2),
          ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Icc 1 M,
            (-1 : ℚ) ^ (k - 1) * ((p : ℚ) ^ 2 * ((m * (m + 1) : ℕ) : ℚ) / ((t * (p - t) : ℕ) : ℚ)) ^ k / (k : ℚ) =
          ∑ k ∈ Finset.Icc 1 M, (-1 : ℚ) ^ (k - 1) / (k : ℚ) * (p : ℚ) ^ (2 * k) *
            ((1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) ^ k) * Psum k n := by
        intro t _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [Psum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [div_pow, mul_pow, ← pow_mul]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [S, Finset.sum_mul, Finset.mul_sum]
    convert hcomb using 1
    rw [Finset.sum_sub_distrib, hsum_eq]; ring
  have hdiff_H := padicGe_sub (padicGe_sub (hlogH (a + b)) (hlogH a) hp) (hlogH b) hp
  have hcomb := padicGe_add hlogR_diff hdiff_H hp
  have hsum_eq :
      (∑ k ∈ Finset.Icc 1 M, (-1 : ℚ) ^ (k - 1) / ↑k * ↑p ^ (2 * k) * S k * Psum k (a + b)) -
      (∑ k ∈ Finset.Icc 1 M, (-1 : ℚ) ^ (k - 1) / ↑k * ↑p ^ (2 * k) * S k * Psum k a) -
      (∑ k ∈ Finset.Icc 1 M, (-1 : ℚ) ^ (k - 1) / ↑k * ↑p ^ (2 * k) * S k * Psum k b) =
      ∑ k ∈ Finset.Icc 1 M,
        (-1 : ℚ) ^ (k - 1) / ↑k * ↑p ^ (2 * k) * S k * (Psum k (a + b) - Psum k a - Psum k b) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  convert hcomb using 1
  linarith

private lemma kazandzidis_ratio_padicGe (p a b : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    padicGe p (3 + padicValNat p a + padicValNat p b + padicValNat p (a + b))
      ((Nat.choose ((a + b) * p) (b * p) : ℚ) / (Nat.choose (a + b) b : ℚ) - 1) := by
  set N := 3 + padicValNat p a + padicValNat p b + padicValNat p (a + b)
  set S : ℕ → ℚ := fun k =>
    ∑ t ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) ^ k
  set Psum : ℕ → ℕ → ℚ := fun k n =>
    ∑ m ∈ Finset.range n, ((m * (m + 1) : ℕ) : ℚ) ^ k
  set R : ℚ := (Nat.choose ((a + b) * p) (b * p) : ℚ) / (Nat.choose (a + b) b : ℚ)
  rcases kazandzidis_truncLog_core p a b N hp hp5 with ⟨hR_ge2, hcore⟩
  have hlog_sum_ge : padicGe p N
      (∑ k ∈ Finset.Icc 1 N, (-1 : ℚ) ^ (k - 1) / (k : ℚ) * (p : ℚ) ^ (2 * k) *
        S k * (Psum k (a + b) - Psum k a - Psum k b)) := by
    refine padicGe_sum hp _ _ (fun k hk => ?_)
    simp only [Finset.mem_Icc] at hk
    rcases odd_faulhaber_dvd k hk.1 with ⟨Rk, hRk_eval, hRk_dvd, _⟩
    have hPdiff : ((2 * k + 1).factorial : ℚ) * (Psum k (a + b) - Psum k a - Psum k b) =
        ((Rk.eval ((a : ℤ) + (b : ℤ)) - Rk.eval (a : ℤ) - Rk.eval (b : ℤ) : ℤ) : ℚ) := by
      have h1 := hRk_eval (a + b); have h2 := hRk_eval a; have h3 := hRk_eval b
      rw [Nat.cast_add] at h1; push_cast; simp only [Psum]; linarith
    have hpow_ab : (p : ℤ) ^ (padicValNat p a + padicValNat p b + padicValNat p (a + b)) ∣
        ((a : ℤ) * (b : ℤ) * ((a : ℤ) + (b : ℤ))) := by
      have h1 : (p : ℤ) ^ padicValNat p a ∣ (a : ℤ) := Int.ofNat_dvd.mpr pow_padicValNat_dvd
      have h2 : (p : ℤ) ^ padicValNat p b ∣ (b : ℤ) := Int.ofNat_dvd.mpr pow_padicValNat_dvd
      have h3 : (p : ℤ) ^ padicValNat p (a + b) ∣ ((a + b : ℕ) : ℤ) := Int.ofNat_dvd.mpr pow_padicValNat_dvd
      push_cast at h3; rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul h1 h2) h3
    have hRk_padic : padicGe p (padicValNat p a + padicValNat p b + padicValNat p (a + b))
        (((2 * k + 1).factorial : ℚ) * (Psum k (a + b) - Psum k a - Psum k b)) := by
      rw [hPdiff]; exact padicGe_int (dvd_trans hpow_ab (hRk_dvd a b))
    have hF_pos : 0 < (2 * k + 1).factorial := Nat.factorial_pos _
    have hF_ne : ((2 * k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hF_pos)
    by_cases hk1 : k = 1
    · subst hk1
      have hW : padicGe p 3 ((p : ℚ) ^ 2 * S 1) := by simpa [S] using wolstenholme_half_sum p hp hp5
      have hP1_eq : Psum 1 (a + b) - Psum 1 a - Psum 1 b = (a : ℚ) * (b : ℚ) * ((a : ℚ) + (b : ℚ)) := by
        have h1 := psum1_formula (a + b); have h2 := psum1_formula a; have h3 := psum1_formula b
        rw [Nat.cast_add] at h1; simp only [Psum, pow_one]; linarith
      have hP1 : padicGe p (padicValNat p a + padicValNat p b + padicValNat p (a + b))
          (Psum 1 (a + b) - Psum 1 a - Psum 1 b) := by
        rw [hP1_eq]; exact_mod_cast padicGe_int hpow_ab
      have hm := padicGe_mul hW hP1
      have hN_eq : 3 + (padicValNat p a + padicValNat p b + padicValNat p (a + b)) = N := by simp only [N]; omega
      rw [hN_eq] at hm
      convert hm using 1; simp
    · have hk2 : 2 ≤ k := by omega
      have hSk : padicGe p 0 (S k) := padicGe_S_k p k hp
      have hp2k : padicGe p (2 * k) ((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k)) :=
        ⟨(-1 : ℤ) ^ (k - 1), 1, Nat.coprime_one_left p, by push_cast; ring⟩
      have hnum : padicGe p (2 * k + (padicValNat p a + padicValNat p b + padicValNat p (a + b)))
          (((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k)) * S k *
            (((2 * k + 1).factorial : ℚ) * (Psum k (a + b) - Psum k a - Psum k b))) := by
        have h1 := padicGe_mul hp2k hSk; rw [add_zero] at h1; exact padicGe_mul h1 hRk_padic
      have hval_bound : 3 + padicValNat p k + padicValNat p (2 * k + 1).factorial ≤ 2 * k := by
        by_cases hk2' : k = 2
        · subst hk2'
          have hfb : 4 * padicValNat p (2 * 2 + 1).factorial ≤ 5 :=
            padicValNat_factorial_bound (m := 5) hp hp5
          have hv2 : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega)
          omega
        · have := k_val_bound_4 p k hp hp5 (by omega); omega
      have hdiv1 := padicGe_div_nat hp (by omega : 0 < k) hnum
        (e2 := N + padicValNat p (2 * k + 1).factorial) (by simp only [N]; omega)
      have hdiv2 := padicGe_div_nat hp hF_pos hdiv1 (e2 := N) (le_refl _)
      convert hdiv2 using 1; field_simp [hF_ne]
  have hlogR : padicGe p N (truncLog N R) := by
    have h := padicGe_add hcore hlog_sum_ge hp
    convert h using 1; ring
  exact padicGe_of_truncLog hp hR_ge2 hlogR le_rfl

private lemma kazandzidis_dvd (p a b : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (p : ℤ) ^ (3 + padicValNat p a + padicValNat p b + padicValNat p (a + b)) ∣
      ((Nat.choose ((a + b) * p) (b * p) : ℤ) - (Nat.choose (a + b) b : ℤ)) := by
  have hR := kazandzidis_ratio_padicGe p a b hp hp5
  have hC_pos : 0 < Nat.choose (a + b) b := Nat.choose_pos (by omega)
  have hC_ne : (Nat.choose (a + b) b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hC_pos)
  have hm := padicGe_mul hR (padicGe_int_zero p (Nat.choose (a + b) b : ℤ))
  rw [add_zero] at hm
  have hdiff : padicGe p (3 + padicValNat p a + padicValNat p b + padicValNat p (a + b))
      ((((Nat.choose ((a + b) * p) (b * p) : ℤ) - (Nat.choose (a + b) b : ℤ)) : ℤ) : ℚ) := by
    convert hm using 1; push_cast; field_simp [hC_ne]
  exact (padicGe_int_iff hp).mp hdiff

private lemma kazandzidis_ratio_approx (p a b : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    let S1 : ℚ := ∑ t ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ)
    let V : ℕ := padicValNat p a + padicValNat p b + padicValNat p (a + b)
    padicGe p (4 + V)
      (((Nat.choose ((a + b) * p) (b * p) : ℚ) / (Nat.choose (a + b) b : ℚ) - 1) -
        (p : ℚ) ^ 2 * S1 * (a : ℚ) * (b : ℚ) * ((a : ℚ) + (b : ℚ))) := by
  intro S1 V
  set N := 4 + V
  set S : ℕ → ℚ := fun k =>
    ∑ t ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) ^ k
  set Psum : ℕ → ℕ → ℚ := fun k n =>
    ∑ m ∈ Finset.range n, ((m * (m + 1) : ℕ) : ℚ) ^ k
  set R : ℚ := (Nat.choose ((a + b) * p) (b * p) : ℚ) / (Nat.choose (a + b) b : ℚ)
  rcases kazandzidis_truncLog_core p a b N hp hp5 with ⟨_, hcore⟩
  have hR_ge3V : padicGe p (3 + V) (R - 1) := by
    simpa [V, R, add_assoc] using kazandzidis_ratio_padicGe p a b hp hp5
  have hlog_sub : padicGe p (2 * (3 + V)) (truncLog N R - (R - 1)) :=
    truncLog_sub_self_padicGe hp hp5 (by omega) (by omega) hR_ge3V
  have hlog_subN : padicGe p N (truncLog N R - (R - 1)) :=
    padicGe_mono hlog_sub (by simp only [N]; omega)
  have hpow_ab : (p : ℤ) ^ V ∣ ((a : ℤ) * (b : ℤ) * ((a : ℤ) + (b : ℤ))) := by
    have h1 : (p : ℤ) ^ padicValNat p a ∣ (a : ℤ) := Int.ofNat_dvd.mpr pow_padicValNat_dvd
    have h2 : (p : ℤ) ^ padicValNat p b ∣ (b : ℤ) := Int.ofNat_dvd.mpr pow_padicValNat_dvd
    have h3 : (p : ℤ) ^ padicValNat p (a + b) ∣ ((a + b : ℕ) : ℤ) := Int.ofNat_dvd.mpr pow_padicValNat_dvd
    push_cast at h3; simp only [V]; rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul h1 h2) h3
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1_not : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  have htail : padicGe p N
      (∑ k ∈ Finset.Icc 2 N, (-1 : ℚ) ^ (k - 1) / (k : ℚ) * (p : ℚ) ^ (2 * k) *
        S k * (Psum k (a + b) - Psum k a - Psum k b)) := by
    refine padicGe_sum hp _ _ (fun k hk => ?_)
    simp only [Finset.mem_Icc] at hk
    by_cases hk2 : k = 2
    · subst hk2
      have hP2_eq : Psum 2 (a + b) - Psum 2 a - Psum 2 b =
          ((a : ℚ) * (b : ℚ) * ((a : ℚ) + (b : ℚ))) *
            (((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (b : ℚ) ^ 2 - 1)) := by
        have h1 := psum2_formula (a + b); have h2 := psum2_formula a; have h3 := psum2_formula b
        rw [Nat.cast_add] at h1; simp only [Psum]; linarith
      have hP2 : padicGe p V (Psum 2 (a + b) - Psum 2 a - Psum 2 b) := by
        rw [hP2_eq]
        have h1 : padicGe p V ((a : ℚ) * (b : ℚ) * ((a : ℚ) + (b : ℚ))) := by exact_mod_cast padicGe_int hpow_ab
        have h2 : padicGe p 0 ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (b : ℚ) ^ 2 - 1) := by
          have hz := padicGe_int_zero p ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 - 1)
          simpa using hz
        simpa [add_zero] using padicGe_mul h1 h2
      have hp4 : padicGe p 4 ((-1 : ℚ) ^ (2 - 1) / (2 : ℚ) * (p : ℚ) ^ (2 * 2)) := by
        have hcop2 : Nat.Coprime 2 p :=
          (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
        exact ⟨-1, 2, hcop2, by push_cast; ring⟩
      have hS2 : padicGe p 0 (S 2) := padicGe_S_k p 2 hp
      have hm := padicGe_mul (padicGe_mul hp4 hS2) hP2
      simpa [N, add_zero] using hm
    · have hk3 : 3 ≤ k := by omega
      rcases odd_faulhaber_dvd k (by omega) with ⟨Rk, hRk_eval, hRk_dvd, _⟩
      have hPdiff : ((2 * k + 1).factorial : ℚ) * (Psum k (a + b) - Psum k a - Psum k b) =
          ((Rk.eval ((a : ℤ) + (b : ℤ)) - Rk.eval (a : ℤ) - Rk.eval (b : ℤ) : ℤ) : ℚ) := by
        have h1 := hRk_eval (a + b); have h2 := hRk_eval a; have h3 := hRk_eval b
        rw [Nat.cast_add] at h1; push_cast; simp only [Psum]; linarith
      have hRk_padic : padicGe p V (((2 * k + 1).factorial : ℚ) * (Psum k (a + b) - Psum k a - Psum k b)) := by
        rw [hPdiff]; exact padicGe_int (dvd_trans hpow_ab (hRk_dvd a b))
      have hF_pos : 0 < (2 * k + 1).factorial := Nat.factorial_pos _
      have hF_ne : ((2 * k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hF_pos)
      have hSk : padicGe p 0 (S k) := padicGe_S_k p k hp
      have hp2k : padicGe p (2 * k) ((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k)) :=
        ⟨(-1 : ℤ) ^ (k - 1), 1, Nat.coprime_one_left p, by push_cast; ring⟩
      have hnum : padicGe p (2 * k + V)
          (((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k)) * S k *
            (((2 * k + 1).factorial : ℚ) * (Psum k (a + b) - Psum k a - Psum k b))) := by
        have h1 := padicGe_mul hp2k hSk; rw [add_zero] at h1; exact padicGe_mul h1 hRk_padic
      have hvb := k_val_bound_4 p k hp hp5 hk3
      have hdiv1 := padicGe_div_nat hp (by omega : 0 < k) hnum
        (e2 := N + padicValNat p (2 * k + 1).factorial) (by simp only [N]; omega)
      have hdiv2 := padicGe_div_nat hp hF_pos hdiv1 (e2 := N) (le_refl _)
      convert hdiv2 using 1; field_simp [hF_ne]
  have hterm1 : (-1 : ℚ) ^ (1 - 1) / (1 : ℚ) * (p : ℚ) ^ (2 * 1) * S 1 *
      (Psum 1 (a + b) - Psum 1 a - Psum 1 b) =
      (p : ℚ) ^ 2 * S1 * (a : ℚ) * (b : ℚ) * ((a : ℚ) + (b : ℚ)) := by
    have hP1 : Psum 1 (a + b) - Psum 1 a - Psum 1 b = (a : ℚ) * (b : ℚ) * ((a : ℚ) + (b : ℚ)) := by
      have h1 := psum1_formula (a + b); have h2 := psum1_formula a; have h3 := psum1_formula b
      rw [Nat.cast_add] at h1; simp only [Psum, pow_one]; linarith
    rw [hP1]; simp only [S, S1, pow_one]; ring
  have hcomb := padicGe_sub (padicGe_add hcore htail hp) hlog_subN hp
  convert hcomb using 1
  have hsum_split :
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℚ) ^ (k - 1) / ↑k * ↑p ^ (2 * k) * S k * (Psum k (a + b) - Psum k a - Psum k b) =
      (p : ℚ) ^ 2 * S1 * ↑a * ↑b * (↑a + ↑b) +
      ∑ k ∈ Finset.Icc 2 N, (-1 : ℚ) ^ (k - 1) / ↑k * ↑p ^ (2 * k) * S k * (Psum k (a + b) - Psum k a - Psum k b) := by
    rw [hsplit, Finset.sum_insert h1_not, Nat.cast_one, hterm1]
  linarith

private lemma kazandzidis_ratio_rel_6 (p r : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    let M := p ^ (r - 1)
    let N := p ^ r
    padicGe p (3 * r + 3)
      (((Nat.choose (4 * N) N : ℚ) / (Nat.choose (4 * M) M : ℚ) - 1) -
        6 * ((Nat.choose (2 * N) N : ℚ) / (Nat.choose (2 * M) M : ℚ) - 1)) := by
  intro M N
  have hMp : M * p = N := by simp only [M, N]; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have h4N : (3 * M + M) * p = 4 * N := by linarith
  have h2N : (M + M) * p = 2 * N := by linarith
  have h4M : 3 * M + M = 4 * M := by ring
  have h2M : M + M = 2 * M := by ring
  set E := 3 * r + 3
  set S : ℕ → ℚ := fun k =>
    ∑ t ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ) ^ k
  set Psum : ℕ → ℕ → ℚ := fun k n =>
    ∑ m ∈ Finset.range n, ((m * (m + 1) : ℕ) : ℚ) ^ k
  set R4 : ℚ := (Nat.choose (4 * N) N : ℚ) / (Nat.choose (4 * M) M : ℚ)
  set R2 : ℚ := (Nat.choose (2 * N) N : ℚ) / (Nat.choose (2 * M) M : ℚ)
  have hcore4 := (kazandzidis_truncLog_core p (3 * M) M E hp hp5).2
  have hcore2 := (kazandzidis_truncLog_core p M M E hp hp5).2
  rw [h4N, hMp, h4M] at hcore4
  rw [h2N, hMp, h2M] at hcore2
  have : Fact p.Prime := ⟨hp⟩
  have hM_val : padicValNat p M = r - 1 := by simp [M]
  have h3M_val : padicValNat p (3 * M) = r - 1 := by
    rw [padicValNat.mul (by omega) (ne_of_gt (pow_pos hp.pos _))]
    have h3 : padicValNat p 3 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    rw [h3, zero_add, hM_val]
  have h4M_val : padicValNat p (4 * M) = r - 1 := by
    rw [padicValNat.mul (by omega) (ne_of_gt (pow_pos hp.pos _))]
    have h4 : padicValNat p 4 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    rw [h4, zero_add, hM_val]
  have h2M_val : padicValNat p (2 * M) = r - 1 := by
    rw [padicValNat.mul (by omega) (ne_of_gt (pow_pos hp.pos _))]
    have h2 : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    rw [h2, zero_add, hM_val]
  have hR4_ge : padicGe p (3 * r) (R4 - 1) := by
    have h := kazandzidis_ratio_padicGe p (3 * M) M hp hp5
    rw [h4N, hMp, h4M, h3M_val, hM_val, h4M_val] at h
    have heq : 3 + (r - 1) + (r - 1) + (r - 1) = 3 * r := by omega
    rwa [heq] at h
  have hR2_ge : padicGe p (3 * r) (R2 - 1) := by
    have h := kazandzidis_ratio_padicGe p M M hp hp5
    rw [h2N, hMp, h2M, hM_val, h2M_val] at h
    have heq : 3 + (r - 1) + (r - 1) + (r - 1) = 3 * r := by omega
    rwa [heq] at h
  have hsub4 : padicGe p E (truncLog E R4 - (R4 - 1)) :=
    padicGe_mono (truncLog_sub_self_padicGe hp hp5 (by omega) (by omega) hR4_ge) (by simp only [E]; omega)
  have hsub2 : padicGe p E (truncLog E R2 - (R2 - 1)) :=
    padicGe_mono (truncLog_sub_self_padicGe hp hp5 (by omega) (by omega) hR2_ge) (by simp only [E]; omega)
  have hsum_diff : padicGe p E
      (∑ k ∈ Finset.Icc 1 E, (-1 : ℚ) ^ (k - 1) / (k : ℚ) * (p : ℚ) ^ (2 * k) * S k *
        ((Psum k (4 * M) - Psum k (3 * M) - Psum k M) - 6 * (Psum k (2 * M) - Psum k M - Psum k M))) := by
    refine padicGe_sum hp _ _ (fun k hk => ?_)
    simp only [Finset.mem_Icc] at hk
    by_cases hk1 : k = 1
    · subst hk1
      have h0 : (Psum 1 (4 * M) - Psum 1 (3 * M) - Psum 1 M) -
          6 * (Psum 1 (2 * M) - Psum 1 M - Psum 1 M) = 0 := by
        have h4 := psum1_formula (4 * M); have h3 := psum1_formula (3 * M)
        have h2 := psum1_formula (2 * M); have h1 := psum1_formula M
        rw [Nat.cast_mul, Nat.cast_ofNat] at h4 h3 h2
        simp only [Psum, pow_one]; linarith
      rw [h0, mul_zero]; exact padicGe_zero p E
    · by_cases hk2 : k = 2
      · subst hk2
        have h120 : (Psum 2 (4 * M) - Psum 2 (3 * M) - Psum 2 M) -
            6 * (Psum 2 (2 * M) - Psum 2 M - Psum 2 M) = 120 * (M : ℚ) ^ 5 := by
          have h4 := psum2_formula (4 * M); have h3 := psum2_formula (3 * M)
          have h2 := psum2_formula (2 * M); have h1 := psum2_formula M
          rw [Nat.cast_mul, Nat.cast_ofNat] at h4 h3 h2
          simp only [Psum]; linarith
        rw [h120]
        have hM5 : padicGe p (5 * (r - 1)) ((M : ℚ) ^ 5) := by
          have hd : (p : ℤ) ^ (5 * (r - 1)) ∣ ((M : ℤ) ^ 5) := by
            simp only [M]; push_cast; rw [← pow_mul, mul_comm]
          exact_mod_cast padicGe_int hd
        have hp4 : padicGe p 4 ((-1 : ℚ) ^ (2 - 1) / (2 : ℚ) * (p : ℚ) ^ (2 * 2) * 120) :=
          ⟨-60, 1, Nat.coprime_one_left p, by push_cast; ring⟩
        have hS2 : padicGe p 0 (S 2) := padicGe_S_k p 2 hp
        have hm := padicGe_mul (padicGe_mul hp4 hS2) hM5
        have hle : E ≤ 4 + 0 + 5 * (r - 1) := by simp only [E]; omega
        have hm' := padicGe_mono hm hle
        convert hm' using 1; ring
      · have hk3 : 3 ≤ k := by omega
        rcases odd_faulhaber_dvd k (by omega) with ⟨Rk, hRk_eval, _, hRk_M5⟩
        have hPdiff : ((2 * k + 1).factorial : ℚ) *
            ((Psum k (4 * M) - Psum k (3 * M) - Psum k M) - 6 * (Psum k (2 * M) - Psum k M - Psum k M)) =
            (((Rk.eval (4 * (M : ℤ)) - Rk.eval (3 * (M : ℤ)) - Rk.eval (M : ℤ)) -
              6 * (Rk.eval (2 * (M : ℤ)) - Rk.eval (M : ℤ) - Rk.eval (M : ℤ)) : ℤ) : ℚ) := by
          have h4 := hRk_eval (4 * M); have h3 := hRk_eval (3 * M)
          have h2 := hRk_eval (2 * M); have h1 := hRk_eval M
          rw [Nat.cast_mul, Nat.cast_ofNat] at h4 h3 h2
          push_cast; simp only [Psum]; linarith
        have hM5_dvd : (p : ℤ) ^ (5 * (r - 1)) ∣ (M : ℤ) ^ 5 := by
          simp only [M]; push_cast; rw [← pow_mul, mul_comm]
        have hRk_padic : padicGe p (5 * (r - 1))
            (((2 * k + 1).factorial : ℚ) *
              ((Psum k (4 * M) - Psum k (3 * M) - Psum k M) - 6 * (Psum k (2 * M) - Psum k M - Psum k M))) := by
          rw [hPdiff]; exact padicGe_int (dvd_trans hM5_dvd (hRk_M5 (M : ℤ)))
        have hF_pos : 0 < (2 * k + 1).factorial := Nat.factorial_pos _
        have hF_ne : ((2 * k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hF_pos)
        have hSk : padicGe p 0 (S k) := padicGe_S_k p k hp
        have hp2k : padicGe p (2 * k) ((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k)) :=
          ⟨(-1 : ℤ) ^ (k - 1), 1, Nat.coprime_one_left p, by push_cast; ring⟩
        have hnum : padicGe p (2 * k + 5 * (r - 1))
            (((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k)) * S k *
              (((2 * k + 1).factorial : ℚ) *
                ((Psum k (4 * M) - Psum k (3 * M) - Psum k M) - 6 * (Psum k (2 * M) - Psum k M - Psum k M)))) := by
          have h1 := padicGe_mul hp2k hSk; rw [add_zero] at h1; exact padicGe_mul h1 hRk_padic
        have hvb := k_val_bound_4 p k hp hp5 hk3
        have hdiv1 := padicGe_div_nat hp (by omega : 0 < k) hnum
          (e2 := E + padicValNat p (2 * k + 1).factorial) (by simp only [E]; omega)
        have hdiv2 := padicGe_div_nat hp hF_pos hdiv1 (e2 := E) (le_refl _)
        convert hdiv2 using 1; field_simp [hF_ne]
  have h6core2 : padicGe p E (6 * (truncLog E R2 -
      ∑ k ∈ Finset.Icc 1 E, (-1 : ℚ) ^ (k - 1) / (k : ℚ) * (p : ℚ) ^ (2 * k) *
        S k * (Psum k (2 * M) - Psum k M - Psum k M))) := by
    have hm := padicGe_mul (padicGe_int_zero p 6) hcore2
    rw [zero_add] at hm; convert hm using 1
  have h6sub2 : padicGe p E (6 * (truncLog E R2 - (R2 - 1))) := by
    have hm := padicGe_mul (padicGe_int_zero p 6) hsub2
    rw [zero_add] at hm; convert hm using 1
  have hlog_rel : padicGe p E (truncLog E R4 - 6 * truncLog E R2) := by
    have h := padicGe_add (padicGe_sub hcore4 h6core2 hp) hsum_diff hp
    have hcomb_eq :
        (∑ k ∈ Finset.Icc 1 E, (-1 : ℚ) ^ (k - 1) / ↑k * ↑p ^ (2 * k) * S k * (Psum k (4 * M) - Psum k (3 * M) - Psum k M)) -
        6 * (∑ k ∈ Finset.Icc 1 E, (-1 : ℚ) ^ (k - 1) / ↑k * ↑p ^ (2 * k) * S k * (Psum k (2 * M) - Psum k M - Psum k M)) =
        ∑ k ∈ Finset.Icc 1 E, (-1 : ℚ) ^ (k - 1) / ↑k * ↑p ^ (2 * k) * S k *
          ((Psum k (4 * M) - Psum k (3 * M) - Psum k M) - 6 * (Psum k (2 * M) - Psum k M - Psum k M)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    convert h using 1
    linarith

  have hfinal := padicGe_sub hlog_rel (padicGe_sub hsub4 h6sub2 hp) hp
  convert hfinal using 1; ring

-- ============================================================
-- Part 4: The Exact Algebraic Identity for a(n)
-- ============================================================

private def Bsum (n : ℕ) : ℚ :=
  42 * (n : ℚ) ^ 2 * ∑ j ∈ Finset.Icc 1 (n - 1),
    (Nat.choose n j : ℚ) ^ 2 / (12 * (n : ℚ) ^ 2 + (j : ℚ) * ((n - j : ℕ) : ℚ))

private lemma choose_mul_choose_shift (n k j : ℕ) (hn : 1 ≤ n) (hjk : j ≤ k) :
    Nat.choose k j * Nat.choose (3 * n + k - 1) k =
      Nat.choose (3 * n + j - 1) j * Nat.choose (3 * n + k - 1) (3 * n + j - 1) := by
  have hpos : 0 < j.factorial * (k - j).factorial * (3 * n - 1).factorial * (3 * n + j - 1).factorial := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := Nat.choose_mul_factorial_mul_factorial hjk
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * n + k - 1 by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 3 * n + j - 1 by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show 3 * n + j - 1 ≤ 3 * n + k - 1 by omega)
  have hs1 : 3 * n + k - 1 - k = 3 * n - 1 := by omega
  have hs2 : 3 * n + j - 1 - j = 3 * n - 1 := by omega
  have hs3 : 3 * n + k - 1 - (3 * n + j - 1) = k - j := by omega
  rw [hs1] at h2; rw [hs2] at h3; rw [hs3] at h4
  have hkf : 0 < k.factorial := Nat.factorial_pos k
  apply Nat.eq_of_mul_eq_mul_right hkf
  calc Nat.choose k j * Nat.choose (3 * n + k - 1) k *
        (j.factorial * (k - j).factorial * (3 * n - 1).factorial * (3 * n + j - 1).factorial) * k.factorial
      = (Nat.choose k j * j.factorial * (k - j).factorial) *
        (Nat.choose (3 * n + k - 1) k * k.factorial * (3 * n - 1).factorial) * (3 * n + j - 1).factorial := by ring
    _ = k.factorial * (3 * n + k - 1).factorial * (3 * n + j - 1).factorial := by rw [h1, h2]
    _ = (Nat.choose (3 * n + j - 1) j * j.factorial * (3 * n - 1).factorial) *
        (Nat.choose (3 * n + k - 1) (3 * n + j - 1) * (3 * n + j - 1).factorial * (k - j).factorial) * k.factorial := by
        rw [h3, h4]; ring
    _ = Nat.choose (3 * n + j - 1) j * Nat.choose (3 * n + k - 1) (3 * n + j - 1) *
        (j.factorial * (k - j).factorial * (3 * n - 1).factorial * (3 * n + j - 1).factorial) * k.factorial := by ring

private lemma hockey_stick_shift (n j : ℕ) (hn : 1 ≤ n) (hjn : j ≤ n) :
    ∑ k ∈ Finset.Icc j n, Nat.choose (3 * n + k - 1) (3 * n + j - 1) =
      Nat.choose (4 * n) (n - j) := by
  have hbij : ∑ k ∈ Finset.Icc j n, Nat.choose (3 * n + k - 1) (3 * n + j - 1) =
      ∑ m ∈ Finset.range (n - j + 1), Nat.choose (m + (3 * n + j - 1)) (3 * n + j - 1) := by
    refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro k1 h1 k2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
    · intro m hm; simp only [Finset.mem_range] at hm
      exact ⟨m + j, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk
      congr 1; omega
  rw [hbij]
  have hhs : ∀ (M K : ℕ), ∑ m ∈ Finset.range (M + 1), Nat.choose (m + K) K = Nat.choose (M + K + 1) (K + 1) := by
    intro M K
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : M + 1 + K + 1 = (M + K + 1) + 1 := by omega
      have h2 : M + 1 + K = M + K + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ (M + K + 1) K, add_comm]
  rw [hhs]
  have h1 : n - j + (3 * n + j - 1) + 1 = 4 * n := by omega
  have h2 : 3 * n + j - 1 + 1 = 3 * n + j := by omega
  rw [h1, h2, ← Nat.choose_symm (show 3 * n + j ≤ 4 * n by omega)]
  congr 1; omega

private lemma term_miracle_eq (n j : ℕ) (hn : 1 ≤ n) (hjn : j ≤ n) :
    (Nat.choose (n - 1) j : ℚ) * (Nat.choose (3 * n + j - 1) j : ℚ) * (Nat.choose (4 * n) (n - j) : ℚ) =
      (Nat.choose (4 * n) n : ℚ) * (Nat.choose n j : ℚ) ^ 2 *
        (3 * ((n - j : ℕ) : ℚ) / (3 * (n : ℚ) + (j : ℚ))) := by
  by_cases hjeq : j = n
  · subst j
    have h0 : Nat.choose (n - 1) n = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]
  · have hjlt : j < n := by omega
    have hden_ne : (3 * (n : ℚ) + (j : ℚ)) ≠ 0 := by positivity
    rw [mul_div_assoc', eq_div_iff hden_ne]
    suffices hnat :
        Nat.choose (n - 1) j * Nat.choose (3 * n + j - 1) j * Nat.choose (4 * n) (n - j) * (3 * n + j) =
        Nat.choose (4 * n) n * Nat.choose n j ^ 2 * (3 * (n - j)) by
      exact_mod_cast hnat
    have hpos : 0 < j.factorial ^ 2 * (n - j).factorial ^ 2 * (3 * n - 1).factorial * (3 * n + j - 1).factorial * n.factorial * n := by
      positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hc1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ n - 1 by omega)
    have hc2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 3 * n + j - 1 by omega)
    have hc3 := Nat.choose_mul_factorial_mul_factorial (show n - j ≤ 4 * n by omega)
    have hc4 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 4 * n by omega)
    have hc5 := Nat.choose_mul_factorial_mul_factorial (show j ≤ n by omega)
    have hs1 : n - 1 - j = n - j - 1 := by omega
    have hs2 : 3 * n + j - 1 - j = 3 * n - 1 := by omega
    have hs3 : 4 * n - (n - j) = 3 * n + j := by omega
    have hs4 : 4 * n - n = 3 * n := by omega
    rw [hs1] at hc1; rw [hs2] at hc2; rw [hs3] at hc3; rw [hs4] at hc4
    have hf1 : (n - j) * (n - j - 1).factorial = (n - j).factorial :=
      Nat.mul_factorial_pred (by omega)
    have hf2 : (3 * n + j) * (3 * n + j - 1).factorial = (3 * n + j).factorial :=
      Nat.mul_factorial_pred (by omega)
    have hf3 : (3 * n) * (3 * n - 1).factorial = (3 * n).factorial :=
      Nat.mul_factorial_pred (by omega)
    have hf4 : n * (n - 1).factorial = n.factorial :=
      Nat.mul_factorial_pred (by omega)
    have hpos2 : 0 < (n - j - 1).factorial := Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_right hpos2
    -- LHS * hpos * (n-j-1)!
    have hlhs :
        Nat.choose (n - 1) j * Nat.choose (3 * n + j - 1) j * Nat.choose (4 * n) (n - j) * (3 * n + j) *
        (j.factorial ^ 2 * (n - j).factorial ^ 2 * (3 * n - 1).factorial * (3 * n + j - 1).factorial * n.factorial * n) *
        (n - j - 1).factorial =
        (4 * n).factorial * n.factorial ^ 2 * (n - j).factorial * (3 * n + j - 1).factorial := by
      calc Nat.choose (n - 1) j * Nat.choose (3 * n + j - 1) j * Nat.choose (4 * n) (n - j) * (3 * n + j) *
            (j.factorial ^ 2 * (n - j).factorial ^ 2 * (3 * n - 1).factorial * (3 * n + j - 1).factorial * n.factorial * n) *
            (n - j - 1).factorial
          = (Nat.choose (n - 1) j * j.factorial * (n - j - 1).factorial) * n *
            (Nat.choose (3 * n + j - 1) j * j.factorial * (3 * n - 1).factorial) *
            (Nat.choose (4 * n) (n - j) * (n - j).factorial * ((3 * n + j) * (3 * n + j - 1).factorial)) *
            (n - j).factorial * n.factorial := by ring
        _ = (n * (n - 1).factorial) * (3 * n + j - 1).factorial *
            (Nat.choose (4 * n) (n - j) * (n - j).factorial * (3 * n + j).factorial) *
            (n - j).factorial * n.factorial := by rw [hc1, hc2, hf2]; ring
        _ = (4 * n).factorial * n.factorial ^ 2 * (n - j).factorial * (3 * n + j - 1).factorial := by
            rw [hf4, hc3]; ring
    have hrhs :
        Nat.choose (4 * n) n * Nat.choose n j ^ 2 * (3 * (n - j)) *
        (j.factorial ^ 2 * (n - j).factorial ^ 2 * (3 * n - 1).factorial * (3 * n + j - 1).factorial * n.factorial * n) *
        (n - j - 1).factorial =
        (4 * n).factorial * n.factorial ^ 2 * (n - j).factorial * (3 * n + j - 1).factorial := by
      calc Nat.choose (4 * n) n * Nat.choose n j ^ 2 * (3 * (n - j)) *
            (j.factorial ^ 2 * (n - j).factorial ^ 2 * (3 * n - 1).factorial * (3 * n + j - 1).factorial * n.factorial * n) *
            (n - j - 1).factorial
          = (Nat.choose (4 * n) n * n.factorial * ((3 * n) * (3 * n - 1).factorial)) *
            (Nat.choose n j * j.factorial * (n - j).factorial) ^ 2 *
            ((n - j) * (n - j - 1).factorial) * (3 * n + j - 1).factorial := by ring
        _ = (Nat.choose (4 * n) n * n.factorial * (3 * n).factorial) *
            n.factorial ^ 2 * (n - j).factorial * (3 * n + j - 1).factorial := by rw [hf3, hc5, hf1]
        _ = (4 * n).factorial * n.factorial ^ 2 * (n - j).factorial * (3 * n + j - 1).factorial := by rw [hc4]
    rw [hlhs, hrhs]

private lemma sum_choose_sq_Icc (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (n - 1), (Nat.choose n j : ℚ) ^ 2 = (Nat.choose (2 * n) n : ℚ) - 2 := by
  have hv : ∑ j ∈ Finset.range (n + 1), Nat.choose n j ^ 2 = Nat.choose (2 * n) n := by
    have h := Nat.add_choose_eq n n n
    have h2n : n + n = 2 * n := by omega
    rw [h2n] at h
    rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose n i * Nat.choose n j)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    rw [Nat.choose_symm (by omega), sq]
  have hsplit : Finset.range (n + 1) = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not : (0 : ℕ) ∉ insert n (Finset.Icc 1 (n - 1)) := by simp; omega
  have hn_not : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
  rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert hn_not] at hv
  simp only [Nat.choose_zero_right, Nat.choose_self, one_pow] at hv
  have hvq : (2 : ℚ) + ∑ j ∈ Finset.Icc 1 (n - 1), (Nat.choose n j : ℚ) ^ 2 = (Nat.choose (2 * n) n : ℚ) := by
    exact_mod_cast (show 2 + ∑ j ∈ Finset.Icc 1 (n - 1), Nat.choose n j ^ 2 = Nat.choose (2 * n) n by omega)
  linarith

private lemma a_eq_miracle (n : ℕ) (hn : 1 ≤ n) :
    ((∑ k ∈ Finset.range (n + 1),
        Ring.choose (-(n : ℤ)) k * Ring.choose (-(3 * (n : ℤ))) k : ℤ) : ℚ) =
      (Nat.choose (4 * n) n : ℚ) * (7 - 3 * (Nat.choose (2 * n) n : ℚ) + Bsum n) := by
  have hstep1 : (∑ k ∈ Finset.range (n + 1),
        Ring.choose (-(n : ℤ)) k * Ring.choose (-(3 * (n : ℤ))) k : ℤ) =
      ((∑ k ∈ Finset.range (n + 1), Nat.choose (n + k - 1) k * Nat.choose (3 * n + k - 1) k : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun k _ => term_eq_nat_choose n k hn)
  rw [hstep1, Int.cast_natCast]
  have hstep2 : ∑ k ∈ Finset.range (n + 1), Nat.choose (n + k - 1) k * Nat.choose (3 * n + k - 1) k =
      ∑ j ∈ Finset.range (n + 1),
        Nat.choose (n - 1) j * Nat.choose (3 * n + j - 1) j * Nat.choose (4 * n) (n - j) := by
    have hcv : ∀ k, Nat.choose (n + k - 1) k =
        ∑ j ∈ Finset.range (k + 1), Nat.choose (n - 1) j * Nat.choose k j := by
      intro k
      have h := Nat.add_choose_eq (n - 1) k k
      have hnk : n - 1 + k = n + k - 1 := by omega
      rw [hnk] at h
      rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose (n - 1) i * Nat.choose k j)]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      rw [Nat.choose_symm (by omega)]
    calc ∑ k ∈ Finset.range (n + 1), Nat.choose (n + k - 1) k * Nat.choose (3 * n + k - 1) k
        = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
            Nat.choose (n - 1) j * (Nat.choose k j * Nat.choose (3 * n + k - 1) k) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [hcv k, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc j n,
            Nat.choose (n - 1) j * (Nat.choose k j * Nat.choose (3 * n + k - 1) k) := by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
          · intro ⟨k, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega
          · intro ⟨k1, j1⟩ _ ⟨k2, j2⟩ _ heq; simp only [Sigma.mk.injEq, heq_eq_eq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
          · intro ⟨j, k⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
            exact ⟨⟨k, j⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
          · intro ⟨k, j⟩ _; rfl
      _ = ∑ j ∈ Finset.range (n + 1),
            Nat.choose (n - 1) j * Nat.choose (3 * n + j - 1) j * Nat.choose (4 * n) (n - j) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [Finset.mem_range] at hj
          have hcongr : ∀ k ∈ Finset.Icc j n,
              Nat.choose (n - 1) j * (Nat.choose k j * Nat.choose (3 * n + k - 1) k) =
              (Nat.choose (n - 1) j * Nat.choose (3 * n + j - 1) j) *
                Nat.choose (3 * n + k - 1) (3 * n + j - 1) := by
            intro k hk; rw [Finset.mem_Icc] at hk
            rw [choose_mul_choose_shift n k j hn hk.1]; ring
          rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, hockey_stick_shift n j hn (by omega)]
  rw [hstep2, Nat.cast_sum]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((Nat.choose (n - 1) j * Nat.choose (3 * n + j - 1) j * Nat.choose (4 * n) (n - j) : ℕ) : ℚ) =
      (Nat.choose (4 * n) n : ℚ) * ((Nat.choose n j : ℚ) ^ 2 *
        (3 * ((n - j : ℕ) : ℚ) / (3 * (n : ℚ) + (j : ℚ)))) := by
    intro j hj; rw [Finset.mem_range] at hj
    push_cast; rw [term_miracle_eq n j hn (by omega)]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hsplit : Finset.range (n + 1) = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not : (0 : ℕ) ∉ insert n (Finset.Icc 1 (n - 1)) := by simp; omega
  have hn_not : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
  rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert hn_not]
  have h0_term : (Nat.choose n 0 : ℚ) ^ 2 * (3 * ((n - 0 : ℕ) : ℚ) / (3 * (n : ℚ) + ((0 : ℕ) : ℚ))) = 1 := by
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, one_mul, Nat.sub_zero, Nat.cast_zero, add_zero]
    exact div_self (mul_ne_zero (by norm_num) hn_ne)
  have hn_term : (Nat.choose n n : ℚ) ^ 2 * (3 * ((n - n : ℕ) : ℚ) / (3 * (n : ℚ) + (n : ℚ))) = 0 := by
    simp
  rw [h0_term, hn_term, zero_add]
  -- Symmetrize the Icc 1 (n-1) sum via j ↦ n - j
  set S := ∑ j ∈ Finset.Icc 1 (n - 1),
    (Nat.choose n j : ℚ) ^ 2 * (3 * ((n - j : ℕ) : ℚ) / (3 * (n : ℚ) + (j : ℚ)))
  have hsym : S = ∑ j ∈ Finset.Icc 1 (n - 1),
      (Nat.choose n j : ℚ) ^ 2 * (3 * (j : ℚ) / (3 * (n : ℚ) + ((n - j : ℕ) : ℚ))) := by
    simp only [S]
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j1 h1 j2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨n - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro j hj; simp only [Finset.mem_Icc] at hj
      rw [Nat.choose_symm (by omega), Nat.sub_sub_self (by omega)]
  have h2S : 2 * S = ∑ j ∈ Finset.Icc 1 (n - 1),
      (Nat.choose n j : ℚ) ^ 2 *
        (-6 + 84 * (n : ℚ) ^ 2 / (12 * (n : ℚ) ^ 2 + (j : ℚ) * ((n - j : ℕ) : ℚ))) := by
    calc 2 * S = S + S := by ring
      _ = (∑ j ∈ Finset.Icc 1 (n - 1),
            (Nat.choose n j : ℚ) ^ 2 * (3 * ((n - j : ℕ) : ℚ) / (3 * (n : ℚ) + (j : ℚ)))) +
          (∑ j ∈ Finset.Icc 1 (n - 1),
            (Nat.choose n j : ℚ) ^ 2 * (3 * (j : ℚ) / (3 * (n : ℚ) + ((n - j : ℕ) : ℚ)))) := by
          conv_rhs => rw [← hsym]
      _ = ∑ j ∈ Finset.Icc 1 (n - 1),
            (Nat.choose n j : ℚ) ^ 2 *
              (3 * ((n - j : ℕ) : ℚ) / (3 * (n : ℚ) + (j : ℚ)) +
               3 * (j : ℚ) / (3 * (n : ℚ) + ((n - j : ℕ) : ℚ))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          simp only [Finset.mem_Icc] at hj
          congr 1
          have hcast : ((n - j : ℕ) : ℚ) = (n : ℚ) - (j : ℚ) := Nat.cast_sub (by omega)
          rw [hcast]
          have hd1 : 3 * (n : ℚ) + (j : ℚ) ≠ 0 := by positivity
          have hd2 : 3 * (n : ℚ) + ((n : ℚ) - (j : ℚ)) ≠ 0 := by
            have : (j : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr (by omega)
            linarith [show (0 : ℚ) < (n : ℚ) from Nat.cast_pos.mpr (by omega)]
          have hprod : 12 * (n : ℚ) ^ 2 + (j : ℚ) * ((n : ℚ) - (j : ℚ)) =
              (3 * (n : ℚ) + (j : ℚ)) * (3 * (n : ℚ) + ((n : ℚ) - (j : ℚ))) := by ring
          rw [hprod]
          field_simp [hd1, hd2]
          ring
  have h2S_eval : 2 * S = -6 * ((Nat.choose (2 * n) n : ℚ) - 2) + 2 * Bsum n := by
    rw [h2S]
    have hsplit_sum : ∑ j ∈ Finset.Icc 1 (n - 1),
        (Nat.choose n j : ℚ) ^ 2 *
          (-6 + 84 * (n : ℚ) ^ 2 / (12 * (n : ℚ) ^ 2 + (j : ℚ) * ((n - j : ℕ) : ℚ))) =
        (-6) * (∑ j ∈ Finset.Icc 1 (n - 1), (Nat.choose n j : ℚ) ^ 2) +
        (84 * (n : ℚ) ^ 2) * (∑ j ∈ Finset.Icc 1 (n - 1),
          (Nat.choose n j : ℚ) ^ 2 / (12 * (n : ℚ) ^ 2 + (j : ℚ) * ((n - j : ℕ) : ℚ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hsplit_sum, sum_choose_sq_Icc n hn]
    simp only [Bsum]; ring
  linarith

-- ============================================================
-- Part 5: Divisibility of the Three Pieces and Main Theorem
-- ============================================================

private lemma padicGe_div_int_coprime {p e : ℕ} {q : ℚ} {d : ℕ} (_hp : Nat.Prime p)
    (hd : Nat.Coprime d p) (hq : padicGe p e q) :
    padicGe p e (q / (d : ℚ)) := by
  rcases hq with ⟨a, b, hb, hq⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  rw [hq]; push_cast; ring

private lemma padicGe_of_zmod_eq_zero {p : ℕ} {z : ℤ} (_hp : Nat.Prime p)
    (hz : (z : ZMod p) = 0) : padicGe p 1 (z : ℚ) := by
  have hd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hz
  exact padicGe_int (e := 1) (by simpa using hd)

private lemma choose_prime_pow_dvd (p s j : ℕ) (hp : Nat.Prime p) (_hs : 1 ≤ s)
    (hj1 : 1 ≤ j) (hjlt : j < p ^ s) :
    p ^ (s - padicValNat p j) ∣ Nat.choose (p ^ s) j := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : j * Nat.choose (p ^ s) j = p ^ s * Nat.choose (p ^ s - 1) (j - 1) := by
    have h := Nat.add_one_mul_choose_eq (p ^ s - 1) (j - 1)
    have h1 : p ^ s - 1 + 1 = p ^ s := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)
    have h2 : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    rw [h1, h2] at h; linarith
  have hps_dvd : p ^ s ∣ j * Nat.choose (p ^ s) j := ⟨Nat.choose (p ^ s - 1) (j - 1), hmul⟩
  set v := padicValNat p j
  have hv_lt : v < s := by
    have hle : p ^ v ≤ j := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hlt : p ^ v < p ^ s := lt_of_le_of_lt hle hjlt
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  rcases pow_padicValNat_dvd (p := p) (n := j) with ⟨j', hj'⟩
  have hj'_not_dvd : ¬ p ∣ j' := by
    intro hd
    rcases hd with ⟨m, rfl⟩
    have hpow : p ^ (v + 1) ∣ j := ⟨m, by rw [hj', pow_succ]; ring⟩
    have hle : v + 1 ≤ v := (padicValNat_dvd_iff_le (by omega : j ≠ 0)).mp hpow
    omega
  have hcop : Nat.Coprime (p ^ (s - v)) j' :=
    (hp.coprime_iff_not_dvd.mpr hj'_not_dvd).pow_left (s - v)
  have hsplit : p ^ s = p ^ v * p ^ (s - v) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hv_lt)]
  have hps_dvd' : p ^ v * p ^ (s - v) ∣ p ^ v * (j' * Nat.choose (p ^ s) j) := by
    rwa [← hsplit, ← mul_assoc, ← hj']
  have hd2 : p ^ (s - v) ∣ j' * Nat.choose (p ^ s) j :=
    (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos v)).mp hps_dvd'
  exact hcop.dvd_of_dvd_mul_left hd2

private lemma choose_two_prime_pow_sub_two (p s : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hs : 1 ≤ s) :
    (p : ℤ) ^ 3 ∣ ((Nat.choose (2 * p ^ s) (p ^ s) : ℤ) - 2) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      have h := kazandzidis_dvd p 1 1 hp hp5
      have h2 : (1 + 1) * p = 2 * p ^ 1 := by ring
      have h1 : 1 * p = p ^ 1 := by ring
      have hc : Nat.choose (1 + 1) 1 = 2 := by decide
      rw [h2, h1, hc] at h
      exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 3 ≤ 3 + padicValNat p 1 + padicValNat p 1 + padicValNat p (1 + 1))) h
    · have hs1 : 1 ≤ s := by omega
      have hih := ih hs1
      have hstep := kazandzidis_dvd p (p ^ s) (p ^ s) hp hp5
      have h2s : (p ^ s + p ^ s) * p = 2 * p ^ (s + 1) := by rw [pow_succ]; ring
      have h1s : p ^ s * p = p ^ (s + 1) := by rw [pow_succ]
      have h2m : p ^ s + p ^ s = 2 * p ^ s := by ring
      rw [h2s, h1s, h2m] at hstep
      have hstep3 : (p : ℤ) ^ 3 ∣ ((Nat.choose (2 * p ^ (s + 1)) (p ^ (s + 1)) : ℤ) - (Nat.choose (2 * p ^ s) (p ^ s) : ℤ)) :=
        dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hstep
      have hsum := dvd_add hstep3 hih
      convert hsum using 1; ring

private lemma piece1_padicGe (p r : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    let M := p ^ (r - 1)
    let N := p ^ r
    padicGe p (3 * r + 3)
      ((Nat.choose (4 * N) N : ℚ) * (7 - 3 * (Nat.choose (2 * N) N : ℚ)) -
       (Nat.choose (4 * M) M : ℚ) * (7 - 3 * (Nat.choose (2 * M) M : ℚ))) := by
  intro M N
  have : Fact p.Prime := ⟨hp⟩
  have hMp : M * p = N := by simp only [M, N]; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have h4N : (3 * M + M) * p = 4 * N := by linarith
  have h2N : (M + M) * p = 2 * N := by linarith
  have h4M : 3 * M + M = 4 * M := by ring
  have h2M : M + M = 2 * M := by ring
  have hM_val : padicValNat p M = r - 1 := by simp [M]
  have h3M_val : padicValNat p (3 * M) = r - 1 := by
    rw [padicValNat.mul (by omega) (ne_of_gt (pow_pos hp.pos _))]
    have h3 : padicValNat p 3 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    rw [h3, zero_add, hM_val]
  have h4M_val : padicValNat p (4 * M) = r - 1 := by
    rw [padicValNat.mul (by omega) (ne_of_gt (pow_pos hp.pos _))]
    have h4 : padicValNat p 4 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    rw [h4, zero_add, hM_val]
  have h2M_val : padicValNat p (2 * M) = r - 1 := by
    rw [padicValNat.mul (by omega) (ne_of_gt (pow_pos hp.pos _))]
    have h2 : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    rw [h2, zero_add, hM_val]
  set W : ℚ := (Nat.choose (2 * N) N : ℚ) / (Nat.choose (2 * M) M : ℚ) - 1
  set R : ℚ := (Nat.choose (4 * N) N : ℚ) / (Nat.choose (4 * M) M : ℚ) - 1
  have hW : padicGe p (3 * r) W := by
    have h := kazandzidis_ratio_padicGe p M M hp hp5
    rw [h2N, hMp, h2M, hM_val, h2M_val] at h
    have heq : 3 + (r - 1) + (r - 1) + (r - 1) = 3 * r := by omega
    rwa [heq] at h
  have hR : padicGe p (3 * r) R := by
    have h := kazandzidis_ratio_padicGe p (3 * M) M hp hp5
    rw [h4N, hMp, h4M, h3M_val, hM_val, h4M_val] at h
    have heq : 3 + (r - 1) + (r - 1) + (r - 1) = 3 * r := by omega
    rwa [heq] at h
  have hrel : padicGe p (3 * r + 3) (R - 6 * W) := kazandzidis_ratio_rel_6 p r hp hp5 hr
  have hC2_sub : padicGe p 3 ((Nat.choose (2 * M) M : ℚ) - 2) := by
    have hd := choose_two_prime_pow_sub_two p (r - 1) hp hp5 (by omega)
    simpa using padicGe_int hd
  have hC2_ne : (Nat.choose (2 * M) M : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hC4_ne : (Nat.choose (4 * M) M : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hN2 : (Nat.choose (2 * N) N : ℚ) = (Nat.choose (2 * M) M : ℚ) * (1 + W) := by
    simp only [W]; field_simp [hC2_ne]; ring
  have hN4 : (Nat.choose (4 * N) N : ℚ) = (Nat.choose (4 * M) M : ℚ) * (1 + R) := by
    simp only [R]; field_simp [hC4_ne]; ring
  have halg :
      (Nat.choose (4 * N) N : ℚ) * (7 - 3 * (Nat.choose (2 * N) N : ℚ)) -
      (Nat.choose (4 * M) M : ℚ) * (7 - 3 * (Nat.choose (2 * M) M : ℚ)) =
      (Nat.choose (4 * M) M : ℚ) *
        ((R - 6 * W) - 3 * ((Nat.choose (2 * M) M : ℚ) - 2) * (R + W) -
          3 * (Nat.choose (2 * M) M : ℚ) * (W * R)) := by
    rw [hN2, hN4]; ring
  rw [halg]
  have ht2 : padicGe p (3 * r + 3) (3 * ((Nat.choose (2 * M) M : ℚ) - 2) * (R + W)) := by
    have h1 := padicGe_mul (padicGe_int_zero p 3) hC2_sub
    rw [zero_add] at h1
    have h2 := padicGe_mul h1 (padicGe_add hR hW hp)
    have heq : 3 + 3 * r = 3 * r + 3 := by omega
    rw [heq] at h2
    convert h2 using 1
  have ht3 : padicGe p (3 * r + 3) (3 * (Nat.choose (2 * M) M : ℚ) * (W * R)) := by
    have hWR := padicGe_mono (padicGe_mul hW hR) (by omega : 3 * r + 3 ≤ 3 * r + 3 * r)
    have h1 := padicGe_mul (padicGe_int_zero p (3 * (Nat.choose (2 * M) M : ℤ))) hWR
    rw [zero_add] at h1
    convert h1 using 1; push_cast; ring
  have hinner := padicGe_sub (padicGe_sub hrel ht2 hp) ht3 hp
  have hm := padicGe_mul (padicGe_int_zero p (Nat.choose (4 * M) M : ℤ)) hinner
  rw [zero_add] at hm
  exact_mod_cast hm

private lemma B_padicGe (p s : ℕ) (hp : Nat.Prime p) (_hp5 : 5 ≤ p) (hs : 1 ≤ s) :
    padicGe p 4 (Bsum (p ^ s)) := by
  have : Fact p.Prime := ⟨hp⟩
  set M := p ^ s
  simp only [Bsum, Finset.mul_sum]
  refine padicGe_sum hp _ _ (fun j hj => ?_)
  simp only [Finset.mem_Icc] at hj
  have hjlt : j < M := by
    have : 1 ≤ M := Nat.one_le_pow _ _ hp.pos
    omega
  set v := padicValNat p j
  have hv_lt : v < s := by
    have hle : p ^ v ≤ j := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hlt : p ^ v < p ^ s := lt_of_le_of_lt hle hjlt
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  rcases pow_padicValNat_dvd (p := p) (n := j) with ⟨j', hj'⟩
  have hj'_ndvd : ¬ p ∣ j' := by
    intro hd; rcases hd with ⟨m, rfl⟩
    have hpow : p ^ (v + 1) ∣ j := ⟨m, by rw [hj', pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le (by omega : j ≠ 0)).mp hpow; omega
  have hMj : p ^ v ∣ M - j := by
    have h1 : p ^ v ∣ M := pow_dvd_pow p (le_of_lt hv_lt)
    exact Nat.dvd_sub h1 (pow_padicValNat_dvd (p := p) (n := j))
  rcases hMj with ⟨k', hk'⟩
  have hk'_ndvd : ¬ p ∣ k' := by
    intro hd
    have h1 : p ^ (v + 1) ∣ M - j := by
      rcases hd with ⟨m, rfl⟩; exact ⟨m, by rw [hk', pow_succ]; ring⟩
    have h2 : p ^ (v + 1) ∣ M := pow_dvd_pow p hv_lt
    have h3 : p ^ (v + 1) ∣ j := by
      have : j = M - (M - j) := (Nat.sub_sub_self (le_of_lt hjlt)).symm
      rw [this]; exact Nat.dvd_sub h2 h1
    have := (padicValNat_dvd_iff_le (by omega : j ≠ 0)).mp h3; omega
  have hden_eq : 12 * M ^ 2 + j * (M - j) = p ^ (2 * v) * (12 * p ^ (2 * (s - v)) + j' * k') := by
    have hM2 : M ^ 2 = p ^ (2 * v) * p ^ (2 * (s - v)) := by
      simp only [M]; rw [← pow_mul, ← pow_add]; congr 1; omega
    have hj_eq : j = p ^ v * j' := hj'
    rw [hM2, hk', hj_eq]
    have : p ^ (2 * v) = p ^ v * p ^ v := by rw [two_mul, pow_add]
    rw [this]; ring
  set D := 12 * p ^ (2 * (s - v)) + j' * k'
  have hD_cop : Nat.Coprime D p := by
    refine (hp.coprime_iff_not_dvd.mpr (fun hd => ?_)).symm
    have hp1 : p ∣ 12 * p ^ (2 * (s - v)) :=
      dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 12
    have hjk : p ∣ j' * k' := (Nat.dvd_add_right hp1).mp hd
    rcases hp.dvd_mul.mp hjk with h | h
    · exact hj'_ndvd h
    · exact hk'_ndvd h
  have hC_dvd : p ^ (s - v) ∣ Nat.choose M j := choose_prime_pow_dvd p s j hp hs hj.1 hjlt
  have hnum_dvd : (p : ℤ) ^ (2 * s + 2 * (s - v)) ∣ (42 * (M : ℤ) ^ 2 * (Nat.choose M j : ℤ) ^ 2) := by
    have h1 : (p : ℤ) ^ (2 * s) ∣ (M : ℤ) ^ 2 := by simp only [M]; push_cast; rw [← pow_mul, mul_comm]
    have h2 : (p : ℤ) ^ (2 * (s - v)) ∣ (Nat.choose M j : ℤ) ^ 2 := by
      have hc : (p : ℤ) ^ (s - v) ∣ (Nat.choose M j : ℤ) := Int.ofNat_dvd.mpr hC_dvd
      have hsq := mul_dvd_mul hc hc
      rw [← pow_add, ← two_mul, ← sq] at hsq; exact hsq
    rw [pow_add]
    exact dvd_mul_of_dvd_right (mul_dvd_mul h1 h2) 42 |> fun h => by convert h using 1; ring
  have hnum_padic : padicGe p (2 * s + 2 * (s - v)) (42 * (M : ℚ) ^ 2 * (Nat.choose M j : ℚ) ^ 2) := by
    exact_mod_cast padicGe_int hnum_dvd
  have hdiv1 := padicGe_div_nat hp (pow_pos hp.pos (2 * v)) hnum_padic (e2 := 4) (by
    rw [padicValNat.prime_pow]; omega)
  have hdiv2 := padicGe_div_int_coprime hp hD_cop hdiv1
  convert hdiv2 using 1
  have hden_q : (12 * (M : ℚ) ^ 2 + (j : ℚ) * ((M - j : ℕ) : ℚ)) = ((p ^ (2 * v) : ℕ) : ℚ) * (D : ℚ) := by
    exact_mod_cast hden_eq
  rw [hden_q]; ring

private lemma choose_p_sub_one_zmod (p k : ℕ) (hp : Nat.Prime p) (hk : k < p) :
    (Nat.choose (p - 1) k : ZMod p) = (-1 : ZMod p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hih := ih (by omega)
    have hpas : Nat.choose p (k + 1) = Nat.choose (p - 1) k + Nat.choose (p - 1) (k + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp.pos, Nat.choose_succ_succ]
    have hp_dvd : p ∣ Nat.choose p (k + 1) := hp.dvd_choose_self (by omega) hk
    have h0 : (Nat.choose p (k + 1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
    have hcast : (Nat.choose p (k + 1) : ZMod p) = (Nat.choose (p - 1) k : ZMod p) + (Nat.choose (p - 1) (k + 1) : ZMod p) := by
      rw [hpas, Nat.cast_add]
    rw [h0, hih] at hcast
    rw [pow_succ]
    linear_combination -hcast

private lemma choose_p_sq_sub_one_sq_zmod (p j : ℕ) (hp : Nat.Prime p) (hj1 : 1 ≤ j) (hjlt : j < p ^ 2)
    (_hndvd : ¬ p ∣ j) :
    (Nat.choose (p ^ 2 - 1) (j - 1) : ZMod p) ^ 2 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p ^ 2 - 1) (k := j - 1)
  have hz : (Nat.choose (p ^ 2 - 1) (j - 1) : ZMod p) =
      (Nat.choose ((p ^ 2 - 1) % p) ((j - 1) % p) : ZMod p) *
      (Nat.choose ((p ^ 2 - 1) / p) ((j - 1) / p) : ZMod p) := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hluc
  have hdiv : (p ^ 2 - 1) / p = p - 1 := by
    have h1 : p ^ 2 - 1 = p * (p - 1) + (p - 1) := by
      have hp1 : 1 ≤ p := hp.pos
      have hmul : p * (p - 1) + (p - 1) + 1 = p ^ 2 := by zify [hp1]; ring
      omega
    rw [h1, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.pos; omega), add_zero]
  have hmod : (p ^ 2 - 1) % p = p - 1 := by
    have h1 : p ^ 2 - 1 = p * (p - 1) + (p - 1) := by
      have hp1 : 1 ≤ p := hp.pos
      have hmul : p * (p - 1) + (p - 1) + 1 = p ^ 2 := by zify [hp1]; ring
      omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := hp.pos; omega)]
  have hjdiv : (j - 1) / p < p := by
    have : j - 1 < p * p := by rw [← sq]; omega
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr this
  rw [hz, hdiv, hmod, choose_p_sub_one_zmod p _ hp (Nat.mod_lt _ hp.pos),
    choose_p_sub_one_zmod p _ hp hjdiv, mul_pow, ← pow_mul, ← pow_mul]
  rw [mul_comm _ 2, pow_mul, mul_comm _ 2, pow_mul]
  norm_num

private lemma B_ndiv_padicGe (p r : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    let N := p ^ r
    padicGe p (3 * r + 3)
      (42 * (N : ℚ) ^ 2 * ∑ j ∈ (Finset.Icc 1 (N - 1)).filter (fun j => ¬ p ∣ j),
        (Nat.choose N j : ℚ) ^ 2 / (12 * (N : ℚ) ^ 2 + (j : ℚ) * ((N - j : ℕ) : ℚ))) := by
  intro N
  have : Fact p.Prime := ⟨hp⟩
  by_cases hr3 : 3 ≤ r
  · rw [Finset.mul_sum]
    refine padicGe_sum hp _ _ (fun j hj => ?_)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    have hjlt : j < N := by have := Nat.one_le_pow r p hp.pos; omega
    have hndvd : ¬ p ∣ j := hj.2
    have hv0 : padicValNat p j = 0 := padicValNat.eq_zero_of_not_dvd hndvd
    have hC_dvd : p ^ r ∣ Nat.choose N j := by
      have h := choose_prime_pow_dvd p r j hp (by omega) hj.1.1 hjlt
      rwa [hv0, Nat.sub_zero] at h
    have hnum_dvd : (p : ℤ) ^ (4 * r) ∣ (42 * (N : ℤ) ^ 2 * (Nat.choose N j : ℤ) ^ 2) := by
      have h1 : (p : ℤ) ^ (2 * r) ∣ (N : ℤ) ^ 2 := by simp only [N]; push_cast; rw [← pow_mul, mul_comm]
      have h2 : (p : ℤ) ^ (2 * r) ∣ (Nat.choose N j : ℤ) ^ 2 := by
        have hc : (p : ℤ) ^ r ∣ (Nat.choose N j : ℤ) := Int.ofNat_dvd.mpr hC_dvd
        have hsq := mul_dvd_mul hc hc
        rw [← pow_add, ← two_mul, ← sq] at hsq; exact hsq
      have h4r : 4 * r = 2 * r + 2 * r := by omega
      rw [h4r, pow_add]
      exact dvd_mul_of_dvd_right (mul_dvd_mul h1 h2) 42 |> fun h => by convert h using 1; ring
    have hD_cop : Nat.Coprime (12 * N ^ 2 + j * (N - j)) p := by
      refine (hp.coprime_iff_not_dvd.mpr (fun hd => ?_)).symm
      have hpN : p ∣ N := dvd_pow_self p (by omega)
      have hp1 : p ∣ 12 * N ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpN (by omega)) 12
      have hjk : p ∣ j * (N - j) := (Nat.dvd_add_right hp1).mp hd
      rcases hp.dvd_mul.mp hjk with h | h
      · exact hndvd h
      · have : p ∣ j := by
          have heq : j = N - (N - j) := (Nat.sub_sub_self (le_of_lt hjlt)).symm
          rw [heq]; exact Nat.dvd_sub hpN h
        exact hndvd this
    have hnum_padic : padicGe p (3 * r + 3) (42 * (N : ℚ) ^ 2 * (Nat.choose N j : ℚ) ^ 2) :=
      padicGe_mono (by exact_mod_cast padicGe_int hnum_dvd) (by omega)
    have hdiv := padicGe_div_int_coprime hp hD_cop hnum_padic
    convert hdiv using 1; push_cast; ring
  · have hr2 : r = 2 := by omega
    subst hr2
    -- For r = 2 (N = p^2), we need padicGe p 9.
    -- Pull out 42 * p^8 and show the remaining sum over (m, s) ∈ range p × Icc 1 (p - 1) has padicGe p 1!
    have hbij :
        ∑ j ∈ (Finset.Icc 1 (p ^ 2 - 1)).filter (fun j => ¬ p ∣ j),
          (Nat.choose (p ^ 2) j : ℚ) ^ 2 / (12 * ((p ^ 2 : ℕ) : ℚ) ^ 2 + (j : ℚ) * ((p ^ 2 - j : ℕ) : ℚ)) =
        (p : ℚ) ^ 4 * ∑ s ∈ Finset.Icc 1 (p - 1), ∑ m ∈ Finset.range p,
          (Nat.choose (p ^ 2 - 1) (m * p + s - 1) : ℚ) ^ 2 /
            (((m * p + s : ℕ) : ℚ) ^ 2 * (12 * ((p ^ 2 : ℕ) : ℚ) ^ 2 + ((m * p + s : ℕ) : ℚ) * ((p ^ 2 - (m * p + s) : ℕ) : ℚ))) := by
      rw [← Finset.sum_product', Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => (j % p, j / p)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_product, Finset.mem_range] at hj ⊢
        have hmod_pos : 1 ≤ j % p := by
          by_contra h0; push Not at h0
          have : j % p = 0 := by omega
          exact hj.2 (Nat.dvd_of_mod_eq_zero this)
        refine ⟨⟨hmod_pos, by have := Nat.mod_lt j hp.pos; omega⟩, ?_⟩
        have hjlt : j < p * p := by rw [← sq]; have := Nat.one_le_pow 2 p hp.pos; omega
        exact (Nat.div_lt_iff_lt_mul hp.pos).mpr hjlt
      · intro j1 _ j2 _ heq
        simp only [Prod.mk.injEq] at heq
        have h1 := Nat.div_add_mod j1 p
        have h2 := Nat.div_add_mod j2 p
        rw [heq.1, heq.2] at h1; linarith
      · intro ⟨s, m⟩ hsm
        simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hsm
        refine ⟨m * p + s, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Icc]
          have hle : m * p + s ≤ p ^ 2 - 1 := by
            have h1 : (m + 1) * p ≤ p * p := Nat.mul_le_mul_right p hsm.2
            have h2 : p * p = p ^ 2 := (sq p).symm
            have hsp : s < p := by have := hsm.1.2; have := hp.pos; omega
            have h3 : m * p + s < p ^ 2 := by linarith
            omega
          refine ⟨⟨by omega, hle⟩, ?_⟩
          intro hd
          have hs_dvd : p ∣ s := (Nat.dvd_add_right (dvd_mul_left p m)).mp hd
          have := Nat.le_of_dvd (by omega) hs_dvd; omega
        · simp only [Prod.mk.injEq]
          rw [mul_comm m p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
            Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
          exact ⟨rfl, rfl⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        have hdivmod : j / p * p + j % p = j := by rw [mul_comm]; exact Nat.div_add_mod j p
        rw [hdivmod]
        have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmul : (j : ℚ) * (Nat.choose (p ^ 2) j : ℚ) = (p : ℚ) ^ 2 * (Nat.choose (p ^ 2 - 1) (j - 1) : ℚ) := by
          have h := Nat.add_one_mul_choose_eq (p ^ 2 - 1) (j - 1)
          have h1 : p ^ 2 - 1 + 1 = p ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow 2 p hp.pos)
          have h2 : j - 1 + 1 = j := Nat.sub_add_cancel hj.1.1
          rw [h1, h2] at h
          have hnat : j * Nat.choose (p ^ 2) j = p ^ 2 * Nat.choose (p ^ 2 - 1) (j - 1) := by linarith
          have hq : (j : ℚ) * (Nat.choose (p ^ 2) j : ℚ) = ((p ^ 2 : ℕ) : ℚ) * (Nat.choose (p ^ 2 - 1) (j - 1) : ℚ) := by
            exact_mod_cast hnat
          simpa using hq
        have hC : (Nat.choose (p ^ 2) j : ℚ) = (p : ℚ) ^ 2 * (Nat.choose (p ^ 2 - 1) (j - 1) : ℚ) / (j : ℚ) := by
          field_simp [hj_ne]; linarith
        rw [hC, div_pow, div_div]; ring
    simp only [N]
    rw [hbij]
    have hinner : padicGe p 1
        (∑ s ∈ Finset.Icc 1 (p - 1), ∑ m ∈ Finset.range p,
          (Nat.choose (p ^ 2 - 1) (m * p + s - 1) : ℚ) ^ 2 /
            (((m * p + s : ℕ) : ℚ) ^ 2 * (12 * ((p ^ 2 : ℕ) : ℚ) ^ 2 + ((m * p + s : ℕ) : ℚ) * ((p ^ 2 - (m * p + s) : ℕ) : ℚ)))) := by
      refine padicGe_sum hp _ _ (fun s hs => ?_)
      simp only [Finset.mem_Icc] at hs
      -- Each term for m ∈ range p is ≡ -1 / s^4 (mod p), so the sum of p terms has padicGe p 1!
      have hterm_approx : ∀ m ∈ Finset.range p,
          padicGe p 1
            ((Nat.choose (p ^ 2 - 1) (m * p + s - 1) : ℚ) ^ 2 /
              (((m * p + s : ℕ) : ℚ) ^ 2 * (12 * ((p ^ 2 : ℕ) : ℚ) ^ 2 + ((m * p + s : ℕ) : ℚ) * ((p ^ 2 - (m * p + s) : ℕ) : ℚ))) -
            (-1 : ℚ) / (s : ℚ) ^ 4) := by
        intro m hm
        rw [Finset.mem_range] at hm
        set j := m * p + s
        have hjlt : j < p ^ 2 := by
          have h1 : (m + 1) * p ≤ p * p := Nat.mul_le_mul_right p hm
          have h2 : p * p = p ^ 2 := (sq p).symm
          have h4 : s < p := by have := hs.2; have := hp.pos; omega
          simp only [j]; linarith
        have hj_ndvd : ¬ p ∣ j := by
          intro hd
          have hs_dvd : p ∣ s := (Nat.dvd_add_right (dvd_mul_left p m)).mp hd
          have := Nat.le_of_dvd (by omega) hs_dvd; omega
        set D := j ^ 2 * (12 * (p ^ 2) ^ 2 + j * (p ^ 2 - j))
        have hD_cop : Nat.Coprime D p := by
          refine (hp.coprime_iff_not_dvd.mpr (fun hd => ?_)).symm
          rcases hp.dvd_mul.mp hd with h1 | h2
          · exact hj_ndvd (hp.dvd_of_dvd_pow h1)
          · have hp1 : p ∣ 12 * (p ^ 2) ^ 2 := dvd_mul_of_dvd_right (dvd_pow (dvd_pow_self p (by omega)) (by omega)) 12
            have hjk : p ∣ j * (p ^ 2 - j) := (Nat.dvd_add_right hp1).mp h2
            rcases hp.dvd_mul.mp hjk with h | h
            · exact hj_ndvd h
            · have : p ∣ j := by
                have heq : j = p ^ 2 - (p ^ 2 - j) := (Nat.sub_sub_self (le_of_lt hjlt)).symm
                rw [heq]; exact Nat.dvd_sub (dvd_pow_self p (by omega)) h
              exact hj_ndvd this
        have hs4_cop : Nat.Coprime (s ^ 4) p :=
          ((hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left 4
        have hdiff_eq :
            (Nat.choose (p ^ 2 - 1) (j - 1) : ℚ) ^ 2 /
              ((j : ℚ) ^ 2 * (12 * ((p ^ 2 : ℕ) : ℚ) ^ 2 + (j : ℚ) * ((p ^ 2 - j : ℕ) : ℚ))) -
            (-1 : ℚ) / (s : ℚ) ^ 4 =
            ((((Nat.choose (p ^ 2 - 1) (j - 1) : ℤ) ^ 2 * (s : ℤ) ^ 4 + (D : ℤ)) : ℤ) : ℚ) / ((D * s ^ 4 : ℕ) : ℚ) := by
          have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
            intro h0; rw [h0] at hD_cop; simp at hD_cop; omega)
          have hs_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hDq : (j : ℚ) ^ 2 * (12 * ((p ^ 2 : ℕ) : ℚ) ^ 2 + (j : ℚ) * ((p ^ 2 - j : ℕ) : ℚ)) = (D : ℚ) := by
            simp only [D]; push_cast; ring
          rw [hDq]; push_cast; field_simp [hD_ne, hs_ne]; ring
        rw [hdiff_eq]
        have hnum_zmod : ((((Nat.choose (p ^ 2 - 1) (j - 1) : ℤ) ^ 2 * (s : ℤ) ^ 4 + (D : ℤ)) : ℤ) : ZMod p) = 0 := by
          push_cast
          have hC1 : (Nat.choose (p ^ 2 - 1) (j - 1) : ZMod p) ^ 2 = 1 :=
            choose_p_sq_sub_one_sq_zmod p j hp (by omega) hjlt hj_ndvd
          have hj_zmod : (j : ZMod p) = (s : ZMod p) := by
            simp only [j]; push_cast; simp
          have hsub_zmod : ((p ^ 2 - j : ℕ) : ZMod p) = -(s : ZMod p) := by
            have hsum : (p ^ 2 - j) + j = p ^ 2 := Nat.sub_add_cancel (le_of_lt hjlt)
            have hz : ((p ^ 2 - j : ℕ) : ZMod p) + (j : ZMod p) = 0 := by
              have : (((p ^ 2 - j) + j : ℕ) : ZMod p) = ((p ^ 2 : ℕ) : ZMod p) := by rw [hsum]
              push_cast at this; simpa using this
            rw [hj_zmod] at hz; linear_combination hz
          have hD_zmod : (D : ZMod p) = -(s : ZMod p) ^ 4 := by
            simp only [D]; push_cast; rw [hj_zmod, hsub_zmod]; simp; ring
          rw [hC1, hD_zmod]; ring
        exact padicGe_div_int_coprime hp (hD_cop.mul_left hs4_cop) (padicGe_of_zmod_eq_zero hp hnum_zmod)
      have hsum_diff := padicGe_sum hp (Finset.range p) _ hterm_approx
      have hconst_sum : ∑ _m ∈ Finset.range p, (-1 : ℚ) / (s : ℚ) ^ 4 = (p : ℚ) * (-1 : ℚ) / (s : ℚ) ^ 4 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hs4_cop : Nat.Coprime (s ^ 4) p :=
        ((hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left 4
      have hconst_ge : padicGe p 1 (∑ _m ∈ Finset.range p, (-1 : ℚ) / (s : ℚ) ^ 4) := by
        rw [hconst_sum]
        exact ⟨-1, s ^ 4, hs4_cop, by push_cast; ring⟩
      have hadd := padicGe_add hsum_diff hconst_ge hp
      convert hadd using 1
      rw [Finset.sum_sub_distrib]; ring
    have hpref : padicGe p 8 (42 * ((p ^ 2 : ℕ) : ℚ) ^ 2 * (p : ℚ) ^ 4) :=
      ⟨42, 1, Nat.coprime_one_left p, by push_cast; ring⟩
    have hm := padicGe_mul hpref hinner
    convert hm using 1; ring

private lemma choose_prime_pow_top_mod (p t s : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (_hs1 : 1 ≤ s) (hsp : s < p) :
    (p : ℤ) ^ 2 ∣ ((Nat.choose (p ^ (t + 1)) (s * p ^ t) : ℤ) - (Nat.choose p s : ℤ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := kazandzidis_dvd p ((p - s) * p ^ t) (s * p ^ t) hp hp5
    have hsum1 : (p - s) * p ^ t + s * p ^ t = p ^ (t + 1) := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hsp), pow_succ']
    have hsum2 : ((p - s) * p ^ t + s * p ^ t) * p = p ^ (t + 2) := by
      rw [hsum1, ← pow_succ]
    have hsum3 : s * p ^ t * p = s * p ^ (t + 1) := by
      rw [mul_assoc, ← pow_succ]
    rw [hsum2, hsum3, hsum1] at hstep
    have hstep2 : (p : ℤ) ^ 2 ∣ ((Nat.choose (p ^ (t + 2)) (s * p ^ (t + 1)) : ℤ) - (Nat.choose (p ^ (t + 1)) (s * p ^ t) : ℤ)) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hstep
    have hadd := dvd_add hstep2 ih
    convert hadd using 1; ring

private lemma B_div_padicGe (p r : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    let M := p ^ (r - 1)
    let N := p ^ r
    padicGe p (3 * r + 3)
      (42 * (M : ℚ) ^ 2 * ∑ u ∈ Finset.Icc 1 (M - 1),
        ((Nat.choose N (p * u) : ℚ) ^ 2 - (Nat.choose M u : ℚ) ^ 2) /
          (12 * (M : ℚ) ^ 2 + (u : ℚ) * ((M - u : ℕ) : ℚ))) := by
  intro M N
  have : Fact p.Prime := ⟨hp⟩
  have hMp : M * p = N := by simp only [M, N]; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  -- Split Icc 1 (M - 1) into low-valuation terms (¬ p^(r-2) ∣ u) and top-valuation terms (p^(r-2) ∣ u)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (M - 1)) (fun u => p ^ (r - 2) ∣ u), mul_add]
  refine padicGe_add ?_ ?_ hp
  · -- Top-valuation terms: u = s * p^(r-2), 1 ≤ s ≤ p - 1
    set S1 : ℚ := ∑ t ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / ((t * (p - t) : ℕ) : ℚ)
    have hbij :
        ∑ u ∈ (Finset.Icc 1 (M - 1)).filter (fun u => p ^ (r - 2) ∣ u),
          ((Nat.choose N (p * u) : ℚ) ^ 2 - (Nat.choose M u : ℚ) ^ 2) /
            (12 * (M : ℚ) ^ 2 + (u : ℚ) * ((M - u : ℕ) : ℚ)) =
        ∑ s ∈ Finset.Icc 1 (p - 1),
          ((Nat.choose N (p * (s * p ^ (r - 2))) : ℚ) ^ 2 - (Nat.choose M (s * p ^ (r - 2)) : ℚ) ^ 2) /
            (12 * (M : ℚ) ^ 2 + ((s * p ^ (r - 2) : ℕ) : ℚ) * ((M - s * p ^ (r - 2) : ℕ) : ℚ)) := by
      symm
      refine Finset.sum_bij (fun s _ => s * p ^ (r - 2)) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_Icc, Finset.mem_filter] at hs ⊢
        have hpos : 1 ≤ p ^ (r - 2) := Nat.one_le_pow _ _ hp.pos
        have hlt : s * p ^ (r - 2) < M := by
          have hM : M = p * p ^ (r - 2) := by
            simp only [M]; rw [← pow_succ']; congr 1; omega
          rw [hM]; exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos _)
        exact ⟨⟨by nlinarith, by omega⟩, dvd_mul_left _ _⟩
      · intro s1 _ s2 _ heq
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) heq
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_Icc] at hu
        rcases hu.2 with ⟨s, rfl⟩
        have hM : M = p ^ (r - 2) * p := by
          simp only [M]; rw [← pow_succ]; congr 1; omega
        have hs_pos : 1 ≤ s := by
          by_contra h0; push Not at h0; interval_cases s; simp at hu
        have hs_lt : s < p := by
          have hlt : p ^ (r - 2) * s < p ^ (r - 2) * p := by
            rw [← hM]; have := Nat.one_le_pow (r - 1) p hp.pos; omega
          exact (Nat.mul_lt_mul_left (pow_pos hp.pos _)).mp hlt
        exact ⟨s, by simp only [Finset.mem_Icc]; omega, mul_comm s _⟩
      · intro s _; rfl
    rw [hbij, Finset.mul_sum]
    -- Compare each s-term to 84 * (p^2 * S1) * p^(3*r - 1) / s^2!
    have hterm_approx : ∀ s ∈ Finset.Icc 1 (p - 1),
        padicGe p (3 * r + 3)
          (42 * (M : ℚ) ^ 2 *
            (((Nat.choose N (p * (s * p ^ (r - 2))) : ℚ) ^ 2 - (Nat.choose M (s * p ^ (r - 2)) : ℚ) ^ 2) /
              (12 * (M : ℚ) ^ 2 + ((s * p ^ (r - 2) : ℕ) : ℚ) * ((M - s * p ^ (r - 2) : ℕ) : ℚ))) -
            84 * ((p : ℚ) ^ 2 * S1) * (p : ℚ) ^ (3 * r - 1) / (s : ℚ) ^ 2) := by
      intro s hs
      simp only [Finset.mem_Icc] at hs
      set u := s * p ^ (r - 2)
      set a := (p - s) * p ^ (r - 2)
      have hab : a + u = M := by
        simp only [a, u, M]; rw [← add_mul, Nat.sub_add_cancel (by omega), ← pow_succ']; congr 1; omega
      have hNpu : (a + u) * p = N := by rw [hab, hMp]
      have hup : u * p = p * u := mul_comm u p
      have hM_sub : M - u = a := by omega
      have hs_cop : Nat.Coprime s p :=
        (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
      have hps_cop : Nat.Coprime (p - s) p :=
        (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm
      have hva : padicValNat p a = r - 2 := by
        simp only [a]; rw [padicValNat.mul (by omega) (ne_of_gt (pow_pos hp.pos _))]
        rw [padicValNat.eq_zero_of_not_dvd (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega), zero_add, padicValNat.prime_pow]
      have hvu : padicValNat p u = r - 2 := by
        simp only [u]; rw [padicValNat.mul (by omega) (ne_of_gt (pow_pos hp.pos _))]
        rw [padicValNat.eq_zero_of_not_dvd (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega), zero_add, padicValNat.prime_pow]
      have hvM : padicValNat p (a + u) = r - 1 := by rw [hab]; simp [M]
      have hV : padicValNat p a + padicValNat p u + padicValNat p (a + u) = 3 * r - 5 := by
        rw [hva, hvu, hvM]; omega
      set Ru : ℚ := (Nat.choose N (p * u) : ℚ) / (Nat.choose M u : ℚ)
      have hC_pos : 0 < Nat.choose M u := Nat.choose_pos (by omega)
      have hC_ne : (Nat.choose M u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hC_pos)
      have hRu_ge : padicGe p (3 * r - 2) (Ru - 1) := by
        have h := kazandzidis_ratio_padicGe p a u hp hp5
        have heq : 3 + padicValNat p a + padicValNat p u + padicValNat p (a + u) = 3 * r - 2 := by
          rw [hva, hvu, hvM]; omega
        rw [heq, hNpu, hup, hab] at h
        exact h
      have hRu_approx : padicGe p (3 * r - 1) ((Ru - 1) - (p : ℚ) ^ 2 * S1 * (a : ℚ) * (u : ℚ) * (M : ℚ)) := by
        have h := kazandzidis_ratio_approx p a u hp hp5
        dsimp only at h
        have heq : 4 + (padicValNat p a + padicValNat p u + padicValNat p (a + u)) = 3 * r - 1 := by
          rw [hva, hvu, hvM]; omega
        rw [heq, hNpu, hup, hab] at h
        convert h using 1
        simp only [Ru, S1, ← hab]; push_cast; ring
      -- Express C(N, p*u)^2 - C(M, u)^2 = C(M, u)^2 * (Ru - 1) * (Ru + 1)
      have hsq_eq : (Nat.choose N (p * u) : ℚ) ^ 2 - (Nat.choose M u : ℚ) ^ 2 =
          (Nat.choose M u : ℚ) ^ 2 * ((Ru - 1) * (Ru + 1)) := by
        simp only [Ru]; field_simp [hC_ne]; ring
      -- Denominator: 12 * M^2 + u * a = p^(2*r - 4) * D where D = 12 * p^2 + s * (p - s)
      set D : ℕ := 12 * p ^ 2 + s * (p - s)
      have hden_nat : 12 * M ^ 2 + u * a = p ^ (2 * r - 4) * D := by
        have hM2 : M ^ 2 = p ^ (2 * r - 4) * p ^ 2 := by
          simp only [M]; rw [← pow_mul, ← pow_add]; congr 1; omega
        have hua : u * a = p ^ (2 * r - 4) * (s * (p - s)) := by
          simp only [u, a]
          have : p ^ (r - 2) * p ^ (r - 2) = p ^ (2 * r - 4) := by rw [← pow_add]; congr 1; omega
          rw [← this]; ring
        rw [hM2, hua]; simp only [D]; ring
      have hD_cop : Nat.Coprime D p := by
        refine (hp.coprime_iff_not_dvd.mpr (fun hd => ?_)).symm
        have hp1 : p ∣ 12 * p ^ 2 := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 12
        have hsp : p ∣ s * (p - s) := (Nat.dvd_add_right hp1).mp hd
        rcases hp.dvd_mul.mp hsp with h | h
        · have := Nat.le_of_dvd (by omega) h; omega
        · have := Nat.le_of_dvd (by omega) h; omega
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h0; rw [h0] at hD_cop; simp at hD_cop; omega)
      -- Let qC = C(M, u) / p (an integer, ≡ (-1)^(s-1) / s mod p)
      have hC_dvd_p : p ∣ Nat.choose M u := by
        have hu_lt_M : u < p ^ (r - 1) := by
          have hM : p ^ (r - 1) = p * p ^ (r - 2) := by rw [← pow_succ']; congr 1; omega
          rw [hM]; exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos _)
        have h := choose_prime_pow_dvd p (r - 1) u hp (by omega) (by
          have := Nat.one_le_pow (r - 2) p hp.pos; simp only [u]; nlinarith [hs.1]) hu_lt_M
        rw [hvu] at h
        have heq : r - 1 - (r - 2) = 1 := by omega
        rw [heq, pow_one] at h; exact h
      rcases hC_dvd_p with ⟨qC, hqC⟩
      -- Show (s * qC)^2 ≡ 1 (mod p)!
      have hsqC_zmod : ((s : ℤ) * (qC : ℤ)) ^ 2 ≡ 1 [ZMOD p] := by
        have htop : (p : ℤ) ^ 2 ∣ ((Nat.choose M u : ℤ) - (Nat.choose p s : ℤ)) := by
          have hr_eq : r - 1 = (r - 2) + 1 := by omega
          simpa [M, u, hr_eq] using choose_prime_pow_top_mod p (r - 2) s hp hp5 hs.1 (by omega)
        have hCps : s * Nat.choose p s = p * Nat.choose (p - 1) (s - 1) := by
          have h := Nat.add_one_mul_choose_eq (p - 1) (s - 1)
          have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
          have h2 : s - 1 + 1 = s := Nat.sub_add_cancel hs.1
          rw [h1, h2] at h; linarith
        have hdiff_p2 : (p : ℤ) ^ 2 ∣ ((p : ℤ) * ((s : ℤ) * (qC : ℤ) - (Nat.choose (p - 1) (s - 1) : ℤ))) := by
          have hmul_s := dvd_mul_of_dvd_right htop (s : ℤ)
          convert hmul_s using 1
          have h1 : (Nat.choose M u : ℤ) = (p : ℤ) * (qC : ℤ) := by exact_mod_cast hqC
          have h2 : (s : ℤ) * (Nat.choose p s : ℤ) = (p : ℤ) * (Nat.choose (p - 1) (s - 1) : ℤ) := by exact_mod_cast hCps
          rw [h1]; linarith
        have hdiff_p : (p : ℤ) ∣ ((s : ℤ) * (qC : ℤ) - (Nat.choose (p - 1) (s - 1) : ℤ)) := by
          rw [sq] at hdiff_p2
          exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp hdiff_p2
        have hz1 : (((s : ℤ) * (qC : ℤ)) : ZMod p) = (Nat.choose (p - 1) (s - 1) : ZMod p) := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiff_p
          push_cast at h0 ⊢; linear_combination h0
        have hz2 : ((((s : ℤ) * (qC : ℤ)) ^ 2 : ℤ) : ZMod p) = (1 : ZMod p) := by
          rw [Int.cast_pow, Int.cast_mul, hz1, choose_p_sub_one_zmod p (s - 1) hp (by omega), ← pow_mul, mul_comm _ 2, pow_mul]
          norm_num
        exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by simpa using hz2)
      -- Now rewrite our main term cleanly:
      -- 42 * M^2 / (p^(2r-4) * D) * (p * qC)^2 * (Ru - 1) * (Ru + 1)
      -- = 42 * p^4 * qC^2 / D * (Ru - 1) * (Ru + 1)
      have hterm_eq :
          42 * (M : ℚ) ^ 2 *
            (((Nat.choose N (p * u) : ℚ) ^ 2 - (Nat.choose M u : ℚ) ^ 2) /
              (12 * (M : ℚ) ^ 2 + (u : ℚ) * ((M - u : ℕ) : ℚ))) =
          42 * (p : ℚ) ^ 4 * ((qC : ℚ) ^ 2 / (D : ℚ)) * ((Ru - 1) * (Ru + 1)) := by
        rw [hM_sub, hsq_eq]
        have hden_q : 12 * (M : ℚ) ^ 2 + (u : ℚ) * (a : ℚ) = (p : ℚ) ^ (2 * r - 4) * (D : ℚ) := by
          exact_mod_cast hden_nat
        have hM2_q : (M : ℚ) ^ 2 = (p : ℚ) ^ (2 * r - 4) * (p : ℚ) ^ 2 := by
          simp only [M]; push_cast; rw [← pow_mul, ← pow_add]; congr 1; omega
        have hCq : (Nat.choose M u : ℚ) = (p : ℚ) * (qC : ℚ) := by exact_mod_cast hqC
        have hp_ne : (p : ℚ) ^ (2 * r - 4) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
        rw [hden_q, hM2_q, hCq]
        field_simp [hp_ne, hD_ne]
      rw [hterm_eq]
      -- Step A: Replace (Ru - 1) * (Ru + 1) with 2 * (p^2 * S1 * a * u * M), error has padicGe p (3*r - 1)
      have hRu_prod_err : padicGe p (3 * r - 1)
          ((Ru - 1) * (Ru + 1) - 2 * ((p : ℚ) ^ 2 * S1 * (a : ℚ) * (u : ℚ) * (M : ℚ))) := by
        have halg : (Ru - 1) * (Ru + 1) - 2 * ((p : ℚ) ^ 2 * S1 * (a : ℚ) * (u : ℚ) * (M : ℚ)) =
            2 * ((Ru - 1) - (p : ℚ) ^ 2 * S1 * (a : ℚ) * (u : ℚ) * (M : ℚ)) + (Ru - 1) ^ 2 := by ring
        rw [halg]
        have h1 : padicGe p (3 * r - 1) (2 * ((Ru - 1) - (p : ℚ) ^ 2 * S1 * (a : ℚ) * (u : ℚ) * (M : ℚ))) := by
          have hm := padicGe_mul (padicGe_int_zero p 2) hRu_approx
          rw [zero_add] at hm; convert hm using 1
        have h2 : padicGe p (3 * r - 1) ((Ru - 1) ^ 2) :=
          padicGe_mono (padicGe_pow hRu_ge 2) (by omega)
        exact padicGe_add h1 h2 hp
      -- Multiply Step A by 42 * p^4 * qC^2 / D (which has padicGe p 4): 4 + (3*r - 1) = 3*r + 3!
      have hpref_ge4 : padicGe p 4 (42 * (p : ℚ) ^ 4 * ((qC : ℚ) ^ 2 / (D : ℚ))) := by
        have h1 : padicGe p 4 (42 * (p : ℚ) ^ 4 * (qC : ℚ) ^ 2) :=
          ⟨42 * (qC : ℤ) ^ 2, 1, Nat.coprime_one_left p, by push_cast; ring⟩
        have h2 := padicGe_div_int_coprime hp hD_cop h1
        convert h2 using 1; ring
      have hstepA : padicGe p (3 * r + 3)
          (42 * (p : ℚ) ^ 4 * ((qC : ℚ) ^ 2 / (D : ℚ)) * ((Ru - 1) * (Ru + 1)) -
           42 * (p : ℚ) ^ 4 * ((qC : ℚ) ^ 2 / (D : ℚ)) * (2 * ((p : ℚ) ^ 2 * S1 * (a : ℚ) * (u : ℚ) * (M : ℚ)))) := by
        have hm := padicGe_mul hpref_ge4 hRu_prod_err
        have heq : 4 + (3 * r - 1) = 3 * r + 3 := by omega
        rw [heq] at hm; convert hm using 1; ring
      -- Step B: Compare 42 * p^4 * qC^2 / D * 2 * (p^2 * S1) * a * u * M with 84 * (p^2 * S1) * p^(3*r - 1) / s^2!
      -- Notice: a * u * M = (p - s) * s * p^(3*r - 5), so p^4 * a * u * M = (p - s) * s * p^(3*r - 1)!
      have hauM : (p : ℚ) ^ 4 * ((a : ℚ) * (u : ℚ) * (M : ℚ)) =
          ((p - s : ℕ) : ℚ) * (s : ℚ) * (p : ℚ) ^ (3 * r - 1) := by
        simp only [a, u, M]
        have hexp : 4 + (r - 2) + (r - 2) + (r - 1) = 3 * r - 1 := by omega
        push_cast
        calc (p : ℚ) ^ 4 * ((↑(p - s) * ↑p ^ (r - 2)) * (↑s * ↑p ^ (r - 2)) * ↑p ^ (r - 1))
            = ↑(p - s) * ↑s * ((p : ℚ) ^ 4 * ↑p ^ (r - 2) * ↑p ^ (r - 2) * ↑p ^ (r - 1)) := by ring
          _ = ↑(p - s) * ↑s * (p : ℚ) ^ (4 + (r - 2) + (r - 2) + (r - 1)) := by
              rw [pow_add, pow_add, pow_add]
          _ = ↑(p - s) * ↑s * (p : ℚ) ^ (3 * r - 1) := by rw [hexp]
      -- Difference in Step B = 84 * (p^2 * S1) * p^(3*r - 1) * (qC^2 * (p - s) * s / D - 1 / s^2)!
      have hW_S1 : padicGe p 3 ((p : ℚ) ^ 2 * S1) := by simpa [S1] using wolstenholme_half_sum p hp hp5
      have hstepB_frac : padicGe p 1 ((qC : ℚ) ^ 2 * ((p - s : ℕ) : ℚ) * (s : ℚ) / (D : ℚ) - 1 / (s : ℚ) ^ 2) := by
        have hs2_cop : Nat.Coprime (s ^ 2) p := hs_cop.pow_left 2
        have hs2_ne : (s : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
        have hrew : (qC : ℚ) ^ 2 * ((p - s : ℕ) : ℚ) * (s : ℚ) / (D : ℚ) - 1 / (s : ℚ) ^ 2 =
            (((((qC : ℤ) ^ 2 * ((p - s : ℕ) : ℤ) * (s : ℤ) ^ 3 - (D : ℤ)) : ℤ)) : ℚ) / ((D * s ^ 2 : ℕ) : ℚ) := by
          push_cast; field_simp [hD_ne, hs2_ne]
        rw [hrew]
        have hnum_zmod : ((((qC : ℤ) ^ 2 * ((p - s : ℕ) : ℤ) * (s : ℤ) ^ 3 - (D : ℤ)) : ℤ) : ZMod p) = 0 := by
          push_cast
          have hps_zmod : ((p - s : ℕ) : ZMod p) = -(s : ZMod p) := by
            have hsum : (p - s) + s = p := Nat.sub_add_cancel (by omega)
            have hz : ((p - s : ℕ) : ZMod p) + (s : ZMod p) = 0 := by
              have : (((p - s) + s : ℕ) : ZMod p) = (p : ZMod p) := by rw [hsum]
              push_cast at this; simpa using this
            linear_combination hz
          have hD_zmod : (D : ZMod p) = -(s : ZMod p) ^ 2 := by
            simp only [D]; push_cast; rw [hps_zmod]; simp; ring
          have hsq_zmod : ((s : ZMod p) * (qC : ZMod p)) ^ 2 = 1 := by
            have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hsqC_zmod
            push_cast at h; exact h
          rw [hps_zmod, hD_zmod]
          calc (qC : ZMod p) ^ 2 * -(s : ZMod p) * (s : ZMod p) ^ 3 - -(s : ZMod p) ^ 2
              = -(s : ZMod p) ^ 2 * ((s : ZMod p) * (qC : ZMod p)) ^ 2 + (s : ZMod p) ^ 2 := by ring
            _ = -(s : ZMod p) ^ 2 * 1 + (s : ZMod p) ^ 2 := by rw [hsq_zmod]
            _ = 0 := by ring
        exact padicGe_div_int_coprime hp (hD_cop.mul_left hs2_cop) (padicGe_of_zmod_eq_zero hp hnum_zmod)
      have hstepB : padicGe p (3 * r + 3)
          (42 * (p : ℚ) ^ 4 * ((qC : ℚ) ^ 2 / (D : ℚ)) * (2 * ((p : ℚ) ^ 2 * S1 * (a : ℚ) * (u : ℚ) * (M : ℚ))) -
           84 * ((p : ℚ) ^ 2 * S1) * (p : ℚ) ^ (3 * r - 1) / (s : ℚ) ^ 2) := by
        have h1 : padicGe p (3 * r - 1) (84 * (p : ℚ) ^ (3 * r - 1)) :=
          ⟨84, 1, Nat.coprime_one_left p, by push_cast; ring⟩
        have h2 := padicGe_mul (padicGe_mul h1 hW_S1) hstepB_frac
        have heq : 3 * r - 1 + 3 + 1 = 3 * r + 3 := by omega
        rw [heq] at h2
        convert h2 using 1
        have : 42 * (p : ℚ) ^ 4 * ((qC : ℚ) ^ 2 / (D : ℚ)) * (2 * ((p : ℚ) ^ 2 * S1 * (a : ℚ) * (u : ℚ) * (M : ℚ))) =
            84 * ((p : ℚ) ^ 2 * S1) * ((p : ℚ) ^ 4 * ((a : ℚ) * (u : ℚ) * (M : ℚ))) * ((qC : ℚ) ^ 2 / (D : ℚ)) := by ring
        rw [this, hauM]; ring
      have hcomb := padicGe_add hstepA hstepB hp
      convert hcomb using 1; ring
    have hsum_err := padicGe_sum hp (Finset.Icc 1 (p - 1)) _ hterm_approx
    -- Now show ∑_{s=1}^{p-1} 84 * (p^2 * S1) * p^(3*r - 1) / s^2 has padicGe p (3*r + 3)!
    have hinv_sq : padicGe p 1 (∑ s ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (s : ℚ) ^ 2) := by
      have hF_cop : Nat.Coprime ((p - 1).factorial ^ 2) p :=
        ((hp.coprime_iff_not_dvd.mpr (fun hd => by
          have := (hp.dvd_factorial.mp hd); omega)).symm).pow_left 2
      have hF_ne : (((p - 1).factorial : ℚ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hsum_int : ∃ z : ℤ,
          ∑ s ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (s : ℚ) ^ 2 = (z : ℚ) / (((p - 1).factorial ^ 2 : ℕ) : ℚ) ∧
          (z : ZMod p) = 0 := by
        refine ⟨∑ s ∈ Finset.Icc 1 (p - 1), (((p - 1).factorial / s : ℕ) : ℤ) ^ 2, ?_, ?_⟩
        · rw [Int.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl (fun s hs => ?_)
          simp only [Finset.mem_Icc] at hs
          have hsd : s ∣ (p - 1).factorial := Nat.dvd_factorial hs.1 hs.2
          have hs_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hmul : (((p - 1).factorial / s : ℕ) : ℚ) * (s : ℚ) = ((p - 1).factorial : ℚ) := by
            exact_mod_cast Nat.div_mul_cancel hsd
          rw [Int.cast_pow, Int.cast_natCast, Nat.cast_pow]
          field_simp [hs_ne, hF_ne]
          rw [← hmul]; ring
        · rw [Int.cast_sum]
          have hcongr : ∀ s ∈ Finset.Icc 1 (p - 1),
              ((((((p - 1).factorial / s : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p)) =
              ((p - 1).factorial : ZMod p) ^ 2 * ((s : ZMod p)⁻¹) ^ 2 := by
            intro s hs; simp only [Finset.mem_Icc] at hs
            have hsd : s ∣ (p - 1).factorial := Nat.dvd_factorial hs.1 hs.2
            have hs_unit : IsUnit (s : ZMod p) :=
              (ZMod.isUnit_iff_coprime _ _).mpr (hp.coprime_iff_not_dvd.mpr (fun hd => by
                have := Nat.le_of_dvd (by omega) hd; omega)).symm
            have hmul : (((p - 1).factorial / s : ℕ) : ZMod p) * (s : ZMod p) = ((p - 1).factorial : ZMod p) := by
              rw [← Nat.cast_mul, Nat.div_mul_cancel hsd]
            have hq : (((p - 1).factorial / s : ℕ) : ZMod p) = ((p - 1).factorial : ZMod p) * (s : ZMod p)⁻¹ := by
              rw [← hmul, mul_assoc, ZMod.mul_inv_of_unit _ hs_unit, mul_one]
            rw [Int.cast_pow, Int.cast_natCast, hq, mul_pow]
          rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
          have hunit_sum : ∑ s ∈ Finset.Icc 1 (p - 1), ((s : ZMod p)⁻¹) ^ 2 = 0 := by
            have h2ne : (2 : ZMod p) ≠ 0 := by
              intro h0
              have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
              have := Nat.le_of_dvd (by omega) this; omega
            have h3ne : (3 : ZMod p) ≠ 0 := by
              intro h0
              have := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
              have := Nat.le_of_dvd (by omega) this; omega
            set T : ZMod p := ∑ s ∈ Finset.Icc 1 (p - 1), ((s : ZMod p)⁻¹) ^ 2
            have h4T : T = 4 * T := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun s _ => (2 * s) % p) ?_ ?_ ?_ ?_
              · intro s hs; simp only [Finset.mem_Icc] at hs ⊢
                have hnd : ¬ p ∣ 2 * s := fun hd => by
                  rcases hp.dvd_mul.mp hd with h2 | hs'
                  · have := Nat.le_of_dvd (by omega) h2; omega
                  · have := Nat.le_of_dvd (by omega) hs'; omega
                have hpos : 0 < (2 * s) % p := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
                have hlt : (2 * s) % p < p := Nat.mod_lt _ hp.pos
                omega
              · intro s1 h1 s2 h2 heq; simp only [Finset.mem_Icc] at h1 h2
                have hz : ((2 * s1 : ℕ) : ZMod p) = ((2 * s2 : ℕ) : ZMod p) := by
                  rw [← ZMod.natCast_mod (2 * s1), ← ZMod.natCast_mod (2 * s2), heq]
                push_cast at hz
                have hs_eq : (s1 : ZMod p) = (s2 : ZMod p) := mul_left_cancel₀ h2ne hz
                have hval := congrArg ZMod.val hs_eq
                rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
                exact hval
              · intro v hv; simp only [Finset.mem_Icc] at hv
                let u := ZMod.val ((2 : ZMod p)⁻¹ * (v : ZMod p))
                have hu_lt : u < p := ZMod.val_lt _
                have hu_cast : (u : ZMod p) = (2 : ZMod p)⁻¹ * (v : ZMod p) := ZMod.natCast_zmod_val _
                have h2u_eq : (2 * u) % p = v := by
                  have h1 : ((2 * u : ℕ) : ZMod p) = (v : ZMod p) := by
                    push_cast; rw [hu_cast, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
                  have hval := congrArg ZMod.val h1
                  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hval
                  exact hval
                have hu_pos : 1 ≤ u := by
                  by_contra h0; push Not at h0; interval_cases u; simp at h2u_eq; omega
                exact ⟨u, by simp only [Finset.mem_Icc]; omega, h2u_eq⟩
              · intro s hs; simp only [Finset.mem_Icc] at hs
                rw [ZMod.natCast_mod]; push_cast
                rw [mul_inv, mul_pow]
                have h4 : (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = 1 := by
                  have : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
                  rw [this, ← mul_pow, mul_inv_cancel₀ h2ne, one_pow]
                rw [← mul_assoc, h4, one_mul]
            have h3T : (3 : ZMod p) * T = 0 := by linear_combination -h4T
            exact (mul_eq_zero.mp h3T).resolve_left h3ne
          rw [hunit_sum, mul_zero]
      rcases hsum_int with ⟨z, hz_eq, hz_zero⟩
      rw [hz_eq]
      exact padicGe_div_int_coprime hp hF_cop (padicGe_of_zmod_eq_zero hp hz_zero)
    have hmain_ge : padicGe p (3 * r + 3)
        (∑ s ∈ Finset.Icc 1 (p - 1), 84 * ((p : ℚ) ^ 2 * S1) * (p : ℚ) ^ (3 * r - 1) / (s : ℚ) ^ 2) := by
      have h1 : padicGe p (3 * r - 1) (84 * (p : ℚ) ^ (3 * r - 1)) :=
        ⟨84, 1, Nat.coprime_one_left p, by push_cast; ring⟩
      have hW_S1 : padicGe p 3 ((p : ℚ) ^ 2 * S1) := by simpa [S1] using wolstenholme_half_sum p hp hp5
      have hm := padicGe_mul (padicGe_mul h1 hW_S1) hinv_sq
      have heq : 3 * r - 1 + 3 + 1 = 3 * r + 3 := by omega
      rw [heq] at hm
      convert hm using 1
      symm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      ring
    have hcomb := padicGe_add hsum_err hmain_ge hp
    convert hcomb using 1
    rw [Finset.sum_sub_distrib]; ring
  · -- Low-valuation terms: ¬ p^(r-2) ∣ u (so v = v_p(u) ≤ r - 3, and every term has v_p ≥ 5*r - 2 - 2*v ≥ 3*r + 4!)
    rw [Finset.mul_sum]
    refine padicGe_sum hp _ _ (fun u hu => ?_)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu
    have hult : u < M := by have := Nat.one_le_pow (r - 1) p hp.pos; omega
    set v := padicValNat p u
    have hv_le : v + 3 ≤ r := by
      by_contra hgt; push Not at hgt
      have hle : r - 2 ≤ v := by omega
      exact hu.2 (dvd_trans (pow_dvd_pow p hle) pow_padicValNat_dvd)
    have hM_sub_pos : 1 ≤ M - u := by omega
    set a := M - u
    have hab : a + u = M := Nat.sub_add_cancel (le_of_lt hult)
    have hNpu : (a + u) * p = N := by rw [hab, hMp]
    have hup : u * p = p * u := mul_comm u p
    rcases pow_padicValNat_dvd (p := p) (n := u) with ⟨u', hu'⟩
    have hu'_ndvd : ¬ p ∣ u' := by
      intro hd; rcases hd with ⟨m, rfl⟩
      have hpow : p ^ (v + 1) ∣ u := ⟨m, by rw [hu', pow_succ]; ring⟩
      have := (padicValNat_dvd_iff_le (by omega : u ≠ 0)).mp hpow; omega
    have hMa : p ^ v ∣ a := by
      have h1 : p ^ v ∣ M := pow_dvd_pow p (by omega)
      exact Nat.dvd_sub h1 (pow_padicValNat_dvd (p := p) (n := u))
    rcases hMa with ⟨a', ha'⟩
    have ha'_ndvd : ¬ p ∣ a' := by
      intro hd
      have h1 : p ^ (v + 1) ∣ a := by
        rcases hd with ⟨m, rfl⟩; exact ⟨m, by rw [ha', pow_succ]; ring⟩
      have h2 : p ^ (v + 1) ∣ M := pow_dvd_pow p (by omega)
      have h3 : p ^ (v + 1) ∣ u := by
        have : u = M - a := by omega
        rw [this]; exact Nat.dvd_sub h2 h1
      have := (padicValNat_dvd_iff_le (by omega : u ≠ 0)).mp h3; omega
    have hva : padicValNat p a = v := by
      rw [ha', padicValNat.mul (ne_of_gt (pow_pos hp.pos v)) (by intro h0; subst h0; exact ha'_ndvd (dvd_zero p))]
      rw [padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd ha'_ndvd, add_zero]
    have hvM : padicValNat p (a + u) = r - 1 := by rw [hab]; simp [M]
    -- Denominator: 12 * M^2 + u * a = p^(2*v) * D with D coprime to p
    set D : ℕ := 12 * p ^ (2 * (r - 1 - v)) + u' * a'
    have hden_eq : 12 * M ^ 2 + u * a = p ^ (2 * v) * D := by
      have hM2 : M ^ 2 = p ^ (2 * v) * p ^ (2 * (r - 1 - v)) := by
        simp only [M]; rw [← pow_mul, ← pow_add]; congr 1; omega
      have hu_eq : u = p ^ v * u' := hu'
      rw [hM2, hu_eq, ha']
      have : p ^ (2 * v) = p ^ v * p ^ v := by rw [two_mul, pow_add]
      rw [this]; simp only [D]; ring
    have hD_cop : Nat.Coprime D p := by
      refine (hp.coprime_iff_not_dvd.mpr (fun hd => ?_)).symm
      have hp1 : p ∣ 12 * p ^ (2 * (r - 1 - v)) :=
        dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 12
      have hua : p ∣ u' * a' := (Nat.dvd_add_right hp1).mp hd
      rcases hp.dvd_mul.mp hua with h | h
      · exact hu'_ndvd h
      · exact ha'_ndvd h
    -- Numerator valuation:
    -- 42 * M^2 : 2*(r - 1)
    -- C(M, u)^2 : 2*(r - 1 - v)
    -- Ru - 1 : 3 + v + v + (r - 1) = r + 2 + 2*v
    -- Ru + 1 : 0
    -- Divided by p^(2*v) : total = 5*r - 2 - 2*v ≥ 3*r + 4 ≥ 3*r + 3!
    set Ru : ℚ := (Nat.choose N (p * u) : ℚ) / (Nat.choose M u : ℚ)
    have hC_ne : (Nat.choose M u : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    have hRu_ge : padicGe p (r + 2 + 2 * v) (Ru - 1) := by
      have h := kazandzidis_ratio_padicGe p a u hp hp5
      have heq : 3 + padicValNat p a + padicValNat p u + padicValNat p (a + u) = r + 2 + 2 * v := by
        rw [hva, hvM]; simp only [v]; omega
      rw [heq, hNpu, hup, hab] at h
      exact h
    have hRu_add : padicGe p 0 (Ru + 1) := by
      have h1 : Ru + 1 = (Ru - 1) + 2 := by ring
      rw [h1]
      exact padicGe_add (padicGe_mono hRu_ge (Nat.zero_le _)) (padicGe_int_zero p 2) hp
    have hC_dvd : p ^ (r - 1 - v) ∣ Nat.choose M u :=
      choose_prime_pow_dvd p (r - 1) u hp (by omega) hu.1.1 hult
    have hM2C2 : padicGe p (2 * (r - 1) + 2 * (r - 1 - v))
        (42 * (M : ℚ) ^ 2 * (Nat.choose M u : ℚ) ^ 2) := by
      have h1 : (p : ℤ) ^ (2 * (r - 1)) ∣ (M : ℤ) ^ 2 := by
        simp only [M]; push_cast; rw [← pow_mul, mul_comm]
      have h2 : (p : ℤ) ^ (2 * (r - 1 - v)) ∣ (Nat.choose M u : ℤ) ^ 2 := by
        have hc : (p : ℤ) ^ (r - 1 - v) ∣ (Nat.choose M u : ℤ) := Int.ofNat_dvd.mpr hC_dvd
        have hsq := mul_dvd_mul hc hc
        rw [← pow_add, ← two_mul, ← sq] at hsq; exact hsq
      have hdvd : (p : ℤ) ^ (2 * (r - 1) + 2 * (r - 1 - v)) ∣ (42 * (M : ℤ) ^ 2 * (Nat.choose M u : ℤ) ^ 2) := by
        rw [pow_add]
        exact dvd_mul_of_dvd_right (mul_dvd_mul h1 h2) 42 |> fun h => by convert h using 1; ring
      exact_mod_cast padicGe_int hdvd
    have hnum := padicGe_mul (padicGe_mul hM2C2 hRu_ge) hRu_add
    have hdiv1 := padicGe_div_nat hp (pow_pos hp.pos (2 * v)) hnum (e2 := 3 * r + 3) (by
      rw [padicValNat.prime_pow]; omega)
    have hdiv2 := padicGe_div_int_coprime hp hD_cop hdiv1
    convert hdiv2 using 1
    have hden_q : 12 * (M : ℚ) ^ 2 + (u : ℚ) * ((M - u : ℕ) : ℚ) = ((p ^ (2 * v) : ℕ) : ℚ) * (D : ℚ) := by
      exact_mod_cast hden_eq
    have hsq_eq : (Nat.choose N (p * u) : ℚ) ^ 2 - (Nat.choose M u : ℚ) ^ 2 =
        (Nat.choose M u : ℚ) ^ 2 * ((Ru - 1) * (Ru + 1)) := by
      simp only [Ru]; field_simp [hC_ne]; ring
    rw [hden_q, hsq_eq]; ring

private lemma B_diff_padicGe (p r : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    padicGe p (3 * r + 3) (Bsum (p ^ r) - Bsum (p ^ (r - 1))) := by
  set M := p ^ (r - 1)
  set N := p ^ r
  have hMp : M * p = N := by simp only [M, N]; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hsplit :
      Bsum N - Bsum M =
        (42 * (M : ℚ) ^ 2 * ∑ u ∈ Finset.Icc 1 (M - 1),
          ((Nat.choose N (p * u) : ℚ) ^ 2 - (Nat.choose M u : ℚ) ^ 2) /
            (12 * (M : ℚ) ^ 2 + (u : ℚ) * ((M - u : ℕ) : ℚ))) +
        (42 * (N : ℚ) ^ 2 * ∑ j ∈ (Finset.Icc 1 (N - 1)).filter (fun j => ¬ p ∣ j),
          (Nat.choose N j : ℚ) ^ 2 / (12 * (N : ℚ) ^ 2 + (j : ℚ) * ((N - j : ℕ) : ℚ))) := by
    simp only [Bsum]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N - 1)) (fun j => p ∣ j), mul_add]
    have hbij :
        42 * (N : ℚ) ^ 2 * ∑ j ∈ (Finset.Icc 1 (N - 1)).filter (fun j => p ∣ j),
          (Nat.choose N j : ℚ) ^ 2 / (12 * (N : ℚ) ^ 2 + (j : ℚ) * ((N - j : ℕ) : ℚ)) =
        42 * (M : ℚ) ^ 2 * ∑ u ∈ Finset.Icc 1 (M - 1),
          (Nat.choose N (p * u) : ℚ) ^ 2 / (12 * (M : ℚ) ^ 2 + (u : ℚ) * ((M - u : ℕ) : ℚ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun u _ => p * u) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_Icc, Finset.mem_filter] at hu ⊢
        have hlt : p * u < N := by
          rw [← hMp, mul_comm M p]; exact Nat.mul_lt_mul_of_pos_left (by have := Nat.one_le_pow (r - 1) p hp.pos; omega) hp.pos
        exact ⟨⟨by nlinarith [hp.pos], by omega⟩, dvd_mul_right p u⟩
      · intro u1 _ u2 _ heq; exact Nat.eq_of_mul_eq_mul_left hp.pos heq
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        rcases hj.2 with ⟨u, rfl⟩
        have hu_pos : 1 ≤ u := by
          by_contra h0; push Not at h0; interval_cases u; simp at hj
        have hu_lt : u < M := by
          have hlt : p * u < p * M := by rw [mul_comm p M, hMp]; have := Nat.one_le_pow r p hp.pos; omega
          exact (Nat.mul_lt_mul_left hp.pos).mp hlt
        exact ⟨u, by simp only [Finset.mem_Icc]; omega, rfl⟩
      · intro u hu
        simp only [Finset.mem_Icc] at hu
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hNq : (N : ℚ) = (p : ℚ) * (M : ℚ) := by rw [← hMp]; push_cast; ring
        have hsub : N - p * u = p * (M - u) := by
          rw [← hMp, mul_comm M p, Nat.mul_sub_left_distrib]
        rw [hsub]; push_cast; rw [hNq]
        have hden : 12 * ((p : ℚ) * (M : ℚ)) ^ 2 + (p : ℚ) * (u : ℚ) * ((p : ℚ) * ((M - u : ℕ) : ℚ)) =
            (p : ℚ) ^ 2 * (12 * (M : ℚ) ^ 2 + (u : ℚ) * ((M - u : ℕ) : ℚ)) := by ring
        rw [hden]
        field_simp [hp_ne]
    rw [hbij]
    have hsub_sum :
        42 * (M : ℚ) ^ 2 * (∑ u ∈ Finset.Icc 1 (M - 1),
          (Nat.choose N (p * u) : ℚ) ^ 2 / (12 * (M : ℚ) ^ 2 + (u : ℚ) * ((M - u : ℕ) : ℚ))) -
        42 * (M : ℚ) ^ 2 * (∑ u ∈ Finset.Icc 1 (M - 1),
          (Nat.choose M u : ℚ) ^ 2 / (12 * (M : ℚ) ^ 2 + (u : ℚ) * ((M - u : ℕ) : ℚ))) =
        42 * (M : ℚ) ^ 2 * ∑ u ∈ Finset.Icc 1 (M - 1),
          ((Nat.choose N (p * u) : ℚ) ^ 2 - (Nat.choose M u : ℚ) ^ 2) /
            (12 * (M : ℚ) ^ 2 + (u : ℚ) * ((M - u : ℕ) : ℚ)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl (fun u _ => by ring)
    linarith
  rw [hsplit]
  exact padicGe_add (B_div_padicGe p r hp hp5 hr) (B_ndiv_padicGe p r hp hp5 hr) hp

theorem wishpool_solution : wishpool_target_prop := by
  intro p r hp hp5 hr
  have : Fact p.Prime := ⟨hp⟩
  set M := p ^ (r - 1)
  set N := p ^ r
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ hp.pos
  have hN_pos : 1 ≤ N := Nat.one_le_pow _ _ hp.pos
  have hMp : M * p = N := by simp only [M, N]; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have h4N : (3 * M + M) * p = 4 * N := by linarith
  have h4M : 3 * M + M = 4 * M := by ring
  have hM_val : padicValNat p M = r - 1 := by simp [M]
  have h3M_val : padicValNat p (3 * M) = r - 1 := by
    rw [padicValNat.mul (by omega) (ne_of_gt (pow_pos hp.pos _))]
    have h3 : padicValNat p 3 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    rw [h3, zero_add, hM_val]
  have h4M_val : padicValNat p (4 * M) = r - 1 := by
    rw [padicValNat.mul (by omega) (ne_of_gt (pow_pos hp.pos _))]
    have h4 : padicValNat p 4 = 0 := padicValNat.eq_zero_of_not_dvd (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    rw [h4, zero_add, hM_val]
  apply (padicGe_int_iff hp).mp
  rw [Int.cast_sub, a_eq_miracle N hN_pos, a_eq_miracle M hM_pos]
  have hdecomp :
      (Nat.choose (4 * N) N : ℚ) * (7 - 3 * (Nat.choose (2 * N) N : ℚ) + Bsum N) -
      (Nat.choose (4 * M) M : ℚ) * (7 - 3 * (Nat.choose (2 * M) M : ℚ) + Bsum M) =
      ((Nat.choose (4 * N) N : ℚ) * (7 - 3 * (Nat.choose (2 * N) N : ℚ)) -
       (Nat.choose (4 * M) M : ℚ) * (7 - 3 * (Nat.choose (2 * M) M : ℚ))) +
      ((Nat.choose (4 * N) N : ℚ) - (Nat.choose (4 * M) M : ℚ)) * Bsum M +
      (Nat.choose (4 * N) N : ℚ) * (Bsum N - Bsum M) := by ring
  rw [hdecomp]
  have hp1 : padicGe p (3 * r + 3)
      ((Nat.choose (4 * N) N : ℚ) * (7 - 3 * (Nat.choose (2 * N) N : ℚ)) -
       (Nat.choose (4 * M) M : ℚ) * (7 - 3 * (Nat.choose (2 * M) M : ℚ))) :=
    piece1_padicGe p r hp hp5 hr
  have hp2a : padicGe p (3 * r + 3) (((Nat.choose (4 * N) N : ℚ) - (Nat.choose (4 * M) M : ℚ)) * Bsum M) := by
    have hC4_diff : padicGe p (3 * r) ((Nat.choose (4 * N) N : ℚ) - (Nat.choose (4 * M) M : ℚ)) := by
      have hd := kazandzidis_dvd p (3 * M) M hp hp5
      rw [h4N, hMp, h4M, h3M_val, hM_val, h4M_val] at hd
      have heq : 3 + (r - 1) + (r - 1) + (r - 1) = 3 * r := by omega
      rw [heq] at hd
      simpa using padicGe_int hd
    have hBM : padicGe p 4 (Bsum M) := B_padicGe p (r - 1) hp hp5 (by omega)
    exact padicGe_mono (padicGe_mul hC4_diff hBM) (by omega)
  have hp2b : padicGe p (3 * r + 3) ((Nat.choose (4 * N) N : ℚ) * (Bsum N - Bsum M)) := by
    have hm := padicGe_mul (padicGe_int_zero p (Nat.choose (4 * N) N : ℤ)) (B_diff_padicGe p r hp hp5 hr)
    rw [zero_add] at hm; exact_mod_cast hm
  exact padicGe_add (padicGe_add hp1 hp2a hp) hp2b hp
