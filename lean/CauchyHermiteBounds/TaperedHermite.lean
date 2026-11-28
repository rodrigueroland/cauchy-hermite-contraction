/-
  TaperedHermite.lean — Theorem A (Exact 2-adic valuation of tapered Hermite recovery,
  cancellation of the +q_i*(a-i) / +8M(a+1) term, and global variational optimality of
  the closed-form taper profile z_j = (3j + 8 + 4^{-j}) / 18).

  100% self-contained pure Lean 4 (no external dependencies, zero sorry, zero custom axioms).
-/

namespace CauchyHermiteBounds

/-- Exact 2-adic valuation of a natural number (`v2Nat 0 = 0` by convention; used for `n > 0`). -/
def v2Nat (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then 1 + v2Nat (n / 2)
  else 0
termination_by n
decreasing_by omega

/-- Binary popcount (sum of binary digits `s_2(n)`). -/
def popcount (n : Nat) : Nat :=
  if h : n = 0 then 0
  else (n % 2) + popcount (n / 2)
termination_by n
decreasing_by omega

/-- Factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem v2Nat_zero : v2Nat 0 = 0 := by
  unfold v2Nat; simp

theorem v2Nat_odd {n : Nat} (h : n % 2 = 1) : v2Nat n = 0 := by
  unfold v2Nat
  have hne : n ≠ 0 := by omega
  simp [hne, h]

theorem v2Nat_two_mul {n : Nat} (hn : n > 0) : v2Nat (2 * n) = 1 + v2Nat n := by
  conv => lhs; unfold v2Nat
  have hne : 2 * n ≠ 0 := by omega
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp [hne, hmod, hdiv]

theorem popcount_zero : popcount 0 = 0 := by
  unfold popcount; simp

theorem popcount_two_mul (n : Nat) : popcount (2 * n) = popcount n := by
  by_cases hn : n = 0
  · subst hn; simp [popcount_zero]
  · conv => lhs; unfold popcount
    have hne : 2 * n ≠ 0 := by omega
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    simp [hne, hmod, hdiv]

theorem popcount_two_mul_add_one (n : Nat) : popcount (2 * n + 1) = 1 + popcount n := by
  conv => lhs; unfold popcount
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hmod, hdiv]

/-- Fundamental carry identity: `popcount (n + 1) + v2Nat (n + 1) = popcount n + 1`. -/
theorem popcount_succ_add_v2Nat_succ (n : Nat) :
    popcount (n + 1) + v2Nat (n + 1) = popcount n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hpar : n % 2 = 0
    · have hk : n = 2 * (n / 2) := by omega
      have hodd : (n + 1) % 2 = 1 := by omega
      rw [v2Nat_odd hodd]
      have h1 : n + 1 = 2 * (n / 2) + 1 := by omega
      rw [h1, popcount_two_mul_add_one]
      conv => rhs; rw [hk, popcount_two_mul]
      omega
    · let k := n / 2
      have hn : n = 2 * k + 1 := by omega
      have hns : n + 1 = 2 * (k + 1) := by omega
      have hlt : k < n := by omega
      have ihk := ih k hlt
      rw [hns, popcount_two_mul, v2Nat_two_mul (by omega)]
      rw [hn, popcount_two_mul_add_one]
      omega

/-- Exact 2-adic valuation of a product of positive natural numbers. -/
theorem v2Nat_mul {a b : Nat} (ha : a > 0) (hb : b > 0) :
    v2Nat (a * b) = v2Nat a + v2Nat b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha2 : a % 2 = 0
    · let a' := a / 2
      have ha' : a' > 0 := by omega
      have ha_eq : a = 2 * a' := by omega
      have hlt : a' < a := by omega
      rw [ha_eq, Nat.mul_assoc, v2Nat_two_mul (Nat.mul_pos ha' hb),
          v2Nat_two_mul ha', ih a' hlt ha' hb]
      omega
    · have ha_odd : a % 2 = 1 := by omega
      rw [v2Nat_odd ha_odd, Nat.zero_add]
      induction b using Nat.strongRecOn with
      | ind b ihb =>
        by_cases hb2 : b % 2 = 0
        · let b' := b / 2
          have hb' : b' > 0 := by omega
          have hb_eq : b = 2 * b' := by omega
          have hltb : b' < b := by omega
          have hmul_eq : a * (2 * b') = 2 * (a * b') := by
            rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
          rw [hb_eq, hmul_eq, v2Nat_two_mul (Nat.mul_pos ha hb'),
              v2Nat_two_mul hb', ihb b' hltb hb']
        · have hb_odd : b % 2 = 1 := by omega
          have hab_odd : (a * b) % 2 = 1 := by
            rw [Nat.mul_mod, ha_odd, hb_odd]
          rw [v2Nat_odd hab_odd, v2Nat_odd hb_odd]

theorem fact_pos (n : Nat) : fact n > 0 := by
  induction n with
  | zero => simp [fact]
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

/-- Legendre's exact theorem for base 2: `v2(n!) + s_2(n) = n`. -/
theorem legendre_v2_fact (n : Nat) : v2Nat (fact n) + popcount n = n := by
  induction n with
  | zero => simp [fact, v2Nat_odd (show 1 % 2 = 1 by decide), popcount_zero]
  | succ k ih =>
    simp only [fact]
    rw [v2Nat_mul (Nat.succ_pos k) (fact_pos k)]
    have hcarry := popcount_succ_add_v2Nat_succ k
    simp only [Nat.succ_eq_add_one] at *
    omega

/-- Subadditivity of binary digit sum: `s_2(a + b) ≤ s_2(a) + s_2(b)`. -/
theorem popcount_add_le (a b : Nat) : popcount (a + b) ≤ popcount a + popcount b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha0 : a = 0
    · subst ha0; simp [popcount_zero]
    · let qa := a / 2; let ra := a % 2
      let qb := b / 2; let rb := b % 2
      have hlt : qa < a := by omega
      have hpa : popcount a = ra + popcount qa := by
        by_cases h : ra = 0
        · have : a = 2 * qa := by omega
          rw [this, popcount_two_mul]; omega
        · have : a = 2 * qa + 1 := by omega
          rw [this, popcount_two_mul_add_one]; omega
      have hpb : popcount b = rb + popcount qb := by
        by_cases h : rb = 0
        · have : b = 2 * qb := by omega
          rw [this, popcount_two_mul]; omega
        · have : b = 2 * qb + 1 := by omega
          rw [this, popcount_two_mul_add_one]; omega
      by_cases hcarry : ra + rb < 2
      · by_cases hsum : ra + rb = 0
        · have hab : a + b = 2 * (qa + qb) := by omega
          rw [hab, popcount_two_mul, hpa, hpb]
          have := ih qa hlt qb; omega
        · have hab : a + b = 2 * (qa + qb) + 1 := by omega
          rw [hab, popcount_two_mul_add_one, hpa, hpb]
          have := ih qa hlt qb; omega
      · have hab : a + b = 2 * (qa + qb + 1) := by omega
        rw [hab, popcount_two_mul, hpa, hpb]
        have h1 : popcount (qa + qb + 1) ≤ popcount (qa + qb) + 1 := by
          have := popcount_succ_add_v2Nat_succ (qa + qb); omega
        have h2 := ih qa hlt qb
        omega

/-- Binary digit sum of `2^k - 1` is exactly `k`. -/
theorem popcount_pow2_sub_one (k : Nat) : popcount (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [popcount_zero]
  | succ m ih =>
    have hpow : 2 ^ m ≥ 1 := Nat.one_le_two_pow
    have heq : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      rw [Nat.pow_succ]; omega
    rw [heq, popcount_two_mul_add_one, ih]
    omega

/-- Exact 2-adic valuation of `(2^k - 1)!`: equals `2^k - 1 - k`. -/
theorem v2_fact_pow2_sub_one (k : Nat) : v2Nat (fact (2 ^ k - 1)) = 2 ^ k - 1 - k := by
  have hL := legendre_v2_fact (2 ^ k - 1)
  rw [popcount_pow2_sub_one] at hL
  omega

/-- Monotonicity of factorial 2-adic valuation: `v2(m1!) + v2(m2!) ≤ v2((m1 + m2)!)`. -/
theorem v2_fact_add_le (m1 m2 : Nat) :
    v2Nat (fact m1) + v2Nat (fact m2) ≤ v2Nat (fact (m1 + m2)) := by
  have h1 := legendre_v2_fact m1
  have h2 := legendre_v2_fact m2
  have h12 := legendre_v2_fact (m1 + m2)
  have hp := popcount_add_le m1 m2
  omega

/-! ### Exact Same-Valuation Distance Loss & Cancellation of `+q_i * (a - i)` -/

/-- Same-valuation distance valuation sum for a node at position `m1 < Dt = 2^k`
    among the `Dt` odd-shifted nodes in `[-Dt, Dt)`:
    `sum_{s' ≠ t'} v2(t' - s') = (Dt - 1) + v2(m1!) + v2((Dt - 1 - m1)!)`. -/
def sameLevelDistLoss (k m1 : Nat) : Nat :=
  (2 ^ k - 1) + v2Nat (fact m1) + v2Nat (fact (2 ^ k - 1 - m1))

theorem pow2_ge_add_one (k : Nat) : 2 ^ k ≥ k + 1 := by
  induction k with
  | zero => simp
  | succ m ih => rw [Nat.pow_succ]; omega

/-- Exact bitwise complement popcount identity: for `m1 < 2^k`,
    `popcount m1 + popcount (2^k - 1 - m1) = k` (zero carries in binary addition `m1 + (2^k - 1 - m1) = 2^k - 1`). -/
theorem popcount_bit_complement (k m1 : Nat) (hm : m1 < 2 ^ k) :
    popcount m1 + popcount (2 ^ k - 1 - m1) = k := by
  induction k generalizing m1 with
  | zero =>
    have h0 : m1 = 0 := by omega
    subst h0; simp [popcount_zero]
  | succ k ih =>
    let q := m1 / 2
    let r := m1 % 2
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hq_lt : q < 2 ^ k := by omega
    have hpow_ge : 2 ^ k ≥ 1 := Nat.one_le_two_pow
    have ihq := ih q hq_lt
    by_cases hr : r = 0
    · have hm1 : m1 = 2 * q := by omega
      have hcomp : 2 ^ (k + 1) - 1 - m1 = 2 * (2 ^ k - 1 - q) + 1 := by omega
      rw [hcomp, hm1, popcount_two_mul, popcount_two_mul_add_one]
      omega
    · have hm1 : m1 = 2 * q + 1 := by omega
      have hcomp : 2 ^ (k + 1) - 1 - m1 = 2 * (2 ^ k - 1 - q) := by omega
      rw [hcomp, hm1, popcount_two_mul_add_one, popcount_two_mul]
      omega

/-- Exact same-level valuation loss for EVERY node position `m1 < 2^k`
    (independent of `m1`, because `C(2^k - 1, m1)` is always odd by zero-carry binary complementation). -/
theorem sameLevelDistLoss_eq (k m1 : Nat) (hm : m1 < 2 ^ k) :
    sameLevelDistLoss k m1 = 2 * (2 ^ k) - 2 - k := by
  unfold sameLevelDistLoss
  have h1 := legendre_v2_fact m1
  have h2 := legendre_v2_fact (2 ^ k - 1 - m1)
  have hc := popcount_bit_complement k m1 hm
  have hpow := pow2_ge_add_one k
  omega

/-- Upper bound on same-level valuation loss for ANY node position `m1 < 2^k`. -/
theorem sameLevelDistLoss_le (k m1 : Nat) (hm : m1 < 2 ^ k) :
    sameLevelDistLoss k m1 ≤ 2 * (2 ^ k) - 2 - k := by
  rw [sameLevelDistLoss_eq k m1 hm]
  exact Nat.le_refl _

/-- Exact equality attained at the boundary node `m1 = 0` (`t = -L + 2^i`). -/
theorem sameLevelDistLoss_boundary_zero (k : Nat) :
    sameLevelDistLoss k 0 = 2 * (2 ^ k) - 2 - k :=
  sameLevelDistLoss_eq k 0 Nat.one_le_two_pow

/--
**Theorem A (Part 1 — Exact Cancellation of `+q_i * (a - i)` / `+8M(a+1)` at EVERY Active Node):**
For any `k = a - i ≥ 0`, any jet order `q ≥ 1`, and EVERY node position `m1 < D_t = 2^k`,
the sum of the same-valuation node loss `q * sameLevelDistLoss k m1` and the jet-shift loss
`(q - 1) * (k + 1)` equals `2 * q * 2^k - q - (k + 1)` IDENTICALLY, with exact cancellation
of `q * k = q * (a - i)` across all active nodes in `S \ {0}`.
-/
theorem theoremA_exact_cancellation_all_nodes (k q m1 : Nat) (hq : q ≥ 1) (hm : m1 < 2 ^ k) :
    q * sameLevelDistLoss k m1 + (q - 1) * (k + 1) = 2 * q * (2 ^ k) - q - (k + 1) := by
  rw [sameLevelDistLoss_eq k m1 hm]
  have hpow := pow2_ge_add_one k
  have h2 : 2 * (2 ^ k) ≥ 2 + k := by omega
  have hcancel :
      q * (2 * (2 ^ k) - 2 - k) + (q - 1) * (k + 1) + q + (k + 1) = 2 * q * (2 ^ k) := by
    have hmul : q * (2 * (2 ^ k) - 2 - k) + q * (2 + k) = q * (2 * (2 ^ k)) := by
      rw [← Nat.mul_add]
      congr 1; omega
    have hq1 : (q - 1) * (k + 1) + (k + 1) = q * (k + 1) := by
      have : (q - 1 + 1) * (k + 1) = q * (k + 1) := by congr 1; omega
      rw [← this, Nat.add_mul, Nat.one_mul]
    have hmul2 : q * (2 * (2 ^ k)) = 2 * q * (2 ^ k) := by rw [← Nat.mul_assoc, Nat.mul_comm q 2]
    have hexp : q * (k + 1) + q = q * (2 + k) := by
      have : q * (k + 1) + q * 1 = q * (2 + k) := by
        rw [← Nat.mul_add]; congr 1; omega
      simpa using this
    omega
  omega

theorem theoremA_exact_cancellation (k q m1 : Nat) (hq : q ≥ 1) (hm : m1 < 2 ^ k) :
    q * sameLevelDistLoss k m1 + (q - 1) * (k + 1) ≤ 2 * q * (2 ^ k) - q - (k + 1) := by
  rw [theoremA_exact_cancellation_all_nodes k q m1 hq hm]
  exact Nat.le_refl _

theorem theoremA_exact_cancellation_equality (k q : Nat) (hq : q ≥ 1) :
    q * sameLevelDistLoss k 0 + (q - 1) * (k + 1) = 2 * q * (2 ^ k) - q - (k + 1) :=
  theoremA_exact_cancellation_all_nodes k q 0 hq Nat.one_le_two_pow

/-! ### Theorem A (Part 2) — Closed-Form Variational Optimal Taper Profile & Global Optimality -/

/-- Integer-scaled closed-form optimal taper profile:
    `zScaled u j = 18 * 4^(u-1) * z_j = (3*j + 8) * 4^(u-1) + 4^(u-1-j)`,
    representing `z_j = (3*j + 8 + 4^{-j}) / 18` for `0 ≤ j < u` without floating point. -/
def zScaled (u j : Nat) : Nat :=
  (3 * j + 8) * 4 ^ (u - 1) + 4 ^ (u - 1 - j)

/-- Explicit finite sum `sum_{r=0}^{n-1} g r`. -/
def finSum (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => finSum g n + g n

theorem finSum_succ (g : Nat → Nat) (n : Nat) :
    finSum g (n + 1) = finSum g n + g n := rfl

theorem finSum_congr {f g : Nat → Nat} {n : Nat} (h : ∀ r < n, f r = g r) :
    finSum f n = finSum g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum_succ]
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)), h m (Nat.lt_succ_self m)]

theorem finSum_le_finSum {f g : Nat → Nat} {n : Nat} (h : ∀ r < n, f r ≤ g r) :
    finSum f n ≤ finSum g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [finSum_succ]
    exact Nat.add_le_add (ih (fun r hr => h r (Nat.lt_succ_of_lt hr))) (h m (Nat.lt_succ_self m))

theorem finSum_add (f g : Nat → Nat) (n : Nat) :
    finSum (fun r => f r + g r) n = finSum f n + finSum g n := by
  induction n with
  | zero => simp [finSum]
  | succ m ih => simp only [finSum_succ, ih]; omega

theorem finSum_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    finSum (fun r => c * f r) n = c * finSum f n := by
  induction n with
  | zero => simp [finSum]
  | succ m ih => simp only [finSum_succ, ih, Nat.mul_add]

theorem finSum_mul_right (f : Nat → Nat) (c : Nat) (n : Nat) :
    finSum (fun r => f r * c) n = finSum f n * c := by
  induction n with
  | zero => simp [finSum]
  | succ m ih => simp only [finSum_succ, ih, Nat.add_mul]

/-- Clean formulation of the positive taper sum: `sum_{r=0}^{j-1} (j - r) * 2^r * f r`. -/
def posSum (f : Nat → Nat) (j : Nat) : Nat :=
  finSum (fun r => (j - r) * 2 ^ r * f r) j

/-- Classic sum: `sum_{r=0}^{n-1} 2^r = 2^n - 1`. -/
theorem finSum_pow2 (n : Nat) : finSum (fun r => 2 ^ r) n = 2 ^ n - 1 := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    rw [finSum_succ, ih, Nat.pow_succ]
    have h := Nat.one_le_two_pow (n := m)
    omega

/-- Classic sum: `sum_{r=0}^{n-1} r * 2^r + 2 * 2^n = n * 2^n + 2`. -/
theorem finSum_r_mul_pow2 (n : Nat) :
    finSum (fun r => r * 2 ^ r) n + 2 * 2 ^ n = n * 2 ^ n + 2 := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    rw [finSum_succ]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have h1 : (m + 1) * (2 * 2 ^ m) = 2 * (m * 2 ^ m) + 2 * 2 ^ m := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
    omega

/-- Geometric sum in base `1/2`: `sum_{r=0}^{j-1} 2^(2*(u-1) - r) = 2^(2*u - 1) - 2^(2*(u-1) + 1 - j)`. -/
theorem finSum_pow2_down (k j : Nat) (hjk : j ≤ k) :
    finSum (fun r => 2 ^ (k - r)) j + 2 ^ (k + 1 - j) = 2 ^ (k + 1) := by
  induction j with
  | zero => simp [finSum]
  | succ m ih =>
    rw [finSum_succ]
    have hm : m ≤ k := by omega
    have ihm := ih hm
    have hstep : 2 ^ (k + 1 - m) = 2 ^ (k - m) + 2 ^ (k + 1 - (m + 1)) := by
      have heq1 : k + 1 - m = (k - m) + 1 := by omega
      have heq2 : k + 1 - (m + 1) = k - m := by omega
      rw [heq1, heq2, Nat.pow_succ]; omega
    omega

/-- Weighted geometric sum: `sum_{r=0}^{j-1} (j - r) * 2^(k - r) = 2 * 2^(k+1) - (j + 2) * 2^(k+1-j)`?
    Actually: `sum_{r=0}^{j-1} (j - r) * 2^(k - r) + 2^(k + 2 - j) = (2 * j - 2) ...`
    Let's write it cleanly in positive terms:
    `sum_{r=0}^{j-1} (j - r) * 2^(k - r) + 2 * 2^(k + 1) = j * 2^(k + 1) + 2 * 2^(k + 1 - j)`!
    Wait: check j=0: 0 + 2*2^(k+1) = 0 + 2*2^(k+1). OK!
    Check j=1: 1*2^k + 2*2^(k+1) = 5*2^k; RHS = 1*2^(k+1) + 2*2^k = 4*2^k. NO!
    Let's check j=1: LHS = 2^k. j=2: 2*2^k + 1*2^(k-1) = 5*2^(k-1).
    General formula: sum_{r=0}^{j-1} (j - r) 2^{-r} = 2*j - 2 + 2^{1-j}!
    Multiply by 2^k:
      sum_{r=0}^{j-1} (j - r) * 2^(k - r) + 2 * 2^k = 2 * j * 2^k + 2^(k + 1 - j)!!
    Check j=0: 0 + 2*2^k = 0 + 2^(k+1). YES!
    Check j=1: 2^k + 2*2^k = 3*2^k; RHS = 2*2^k + 2^k = 3*2^k. YES!
    Check j=2: (2*2^k + 2^(k-1)) + 2*2^k = 9*2^(k-1); RHS = 4*2^k + 2^(k-1) = 9*2^(k-1). YES!
-/
theorem finSum_j_sub_r_pow2_down (k j : Nat) (hjk : j ≤ k) :
    finSum (fun r => (j - r) * 2 ^ (k - r)) j + 2 * 2 ^ k = 2 * j * 2 ^ k + 2 ^ (k + 1 - j) := by
  induction j with
  | zero =>
    simp only [finSum, Nat.zero_add, Nat.mul_zero, Nat.sub_zero, Nat.pow_succ]; omega
  | succ m ih =>
    have hm : m ≤ k := by omega
    have ihm := ih hm
    have hsplit :
        finSum (fun r => (m + 1 - r) * 2 ^ (k - r)) (m + 1) =
        finSum (fun r => (m - r) * 2 ^ (k - r)) m + finSum (fun r => 2 ^ (k - r)) (m + 1) := by
      rw [finSum_succ]
      have hterm : (m + 1 - m) * 2 ^ (k - m) = 2 ^ (k - m) := by simp
      rw [hterm]
      rw [finSum_succ (fun r => 2 ^ (k - r)) m]
      have hsum :
          finSum (fun r => (m + 1 - r) * 2 ^ (k - r)) m =
          finSum (fun r => (m - r) * 2 ^ (k - r)) m + finSum (fun r => 2 ^ (k - r)) m := by
        rw [← finSum_add]
        apply finSum_congr
        intro r hr
        have : m + 1 - r = (m - r) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      omega
    rw [hsplit]
    have hdown := finSum_pow2_down k (m + 1) hjk
    have hrem : k + 1 - (m + 1) = k - m := by omega
    have hstep : 2 ^ (k + 1 - m) = 2 ^ (k - m) + 2 ^ (k + 1 - (m + 1)) := by
      have e1 : k + 1 - m = (k - m) + 1 := by omega
      rw [e1, hrem, Nat.pow_succ]; omega
    have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmul : 2 * (m + 1) * 2 ^ k = 2 * m * 2 ^ k + 2 * 2 ^ k := by
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this, Nat.add_mul]
    rw [hrem] at hdown hstep ⊢
    omega

theorem finSum_S1_exact (j : Nat) :
    finSum (fun r => (j - r) * (3 * r + 8) * 2 ^ r) j + 2 * 2 ^ j + 2 * j =
    6 * j * 2 ^ j + 2 := by
  induction j with
  | zero => simp [finSum]
  | succ m ih =>
    rw [finSum_succ]
    have hlast : (m + 1 - m) * (3 * m + 8) * 2 ^ m = (3 * m + 8) * 2 ^ m := by simp
    rw [hlast]
    have hdecomp :
        finSum (fun r => (m + 1 - r) * (3 * r + 8) * 2 ^ r) m =
        finSum (fun r => (m - r) * (3 * r + 8) * 2 ^ r) m +
        finSum (fun r => (3 * r + 8) * 2 ^ r) m := by
      rw [← finSum_add]
      apply finSum_congr
      intro r hr
      have : m + 1 - r = (m - r) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul, Nat.add_mul]
    rw [hdecomp]
    have hlin :
        finSum (fun r => (3 * r + 8) * 2 ^ r) m + 2 = 3 * (m * 2 ^ m) + 2 * 2 ^ m := by
      have hsp :
          finSum (fun r => (3 * r + 8) * 2 ^ r) m =
          3 * finSum (fun r => r * 2 ^ r) m + 8 * finSum (fun r => 2 ^ r) m := by
        rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
        apply finSum_congr
        intro r _
        rw [Nat.add_mul, Nat.mul_assoc]
      rw [hsp, finSum_pow2]
      have hr := finSum_r_mul_pow2 m
      have hp := Nat.one_le_two_pow (n := m)
      omega
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hm1 : 6 * (m + 1) * (2 * 2 ^ m) = 12 * (m * 2 ^ m) + 12 * 2 ^ m := by
      have : 6 * (m + 1) = 6 * m + 6 := by omega
      rw [this, Nat.add_mul]
      have : 6 * m * (2 * 2 ^ m) = 12 * (m * 2 ^ m) := by
        calc 6 * m * (2 * 2 ^ m) = (6 * 2) * (m * 2 ^ m) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm m 2, ← Nat.mul_assoc]
          _ = 12 * (m * 2 ^ m) := rfl
      omega
    have hm3 : (3 * m + 8) * 2 ^ m = 3 * (m * 2 ^ m) + 8 * 2 ^ m := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hm4 : 6 * m * 2 ^ m = 6 * (m * 2 ^ m) := by rw [Nat.mul_assoc]
    rw [hm1, hm3]
    rw [hm4] at ih
    omega

/--
**Theorem A (Part 2 — Exact Fixed-Point Identity for the Closed-Form Optimal Taper):**
For EVERY `u ≥ 1` and EVERY `j < u`, the integer-scaled profile `zScaled u j = 18 * 4^(u-1) * z_j`
satisfies the exact tapered Hermite equation:
  `2 * zScaled u j * 2^j = posSum (zScaled u) j + 18 * 4^(u-1) * 2^j`,
i.e. `2 z_j - sum_{k=1}^{j} (k / 2^k) z_{j-k} = 1` identically at EVERY level `j = 0..u-1`!
-/
theorem theoremA_optimal_taper_identity (u j : Nat) (hu : u ≥ 1) (hj : j < u) :
    2 * zScaled u j * 2 ^ j = posSum (zScaled u) j + 18 * 4 ^ (u - 1) * 2 ^ j := by
  unfold posSum zScaled
  let P := 4 ^ (u - 1)
  have hP_pow2 : P = 2 ^ (2 * (u - 1)) := by
    show 4 ^ (u - 1) = 2 ^ (2 * (u - 1))
    rw [Nat.pow_mul]
  have hsplit :
      finSum (fun r => (j - r) * 2 ^ r * ((3 * r + 8) * P + 4 ^ (u - 1 - r))) j =
      finSum (fun r => (j - r) * (3 * r + 8) * 2 ^ r) j * P +
      finSum (fun r => (j - r) * 2 ^ (2 * (u - 1) - r)) j := by
    rw [← finSum_mul_right, ← finSum_add]
    apply finSum_congr
    intro r hr
    have h4r : 4 ^ (u - 1 - r) = 2 ^ (2 * (u - 1 - r)) := by rw [Nat.pow_mul]
    have h2r : 2 ^ r * 2 ^ (2 * (u - 1 - r)) = 2 ^ (2 * (u - 1) - r) := by
      rw [← Nat.pow_add]
      congr 1; omega
    calc (j - r) * 2 ^ r * ((3 * r + 8) * P + 4 ^ (u - 1 - r))
        = (j - r) * 2 ^ r * ((3 * r + 8) * P) + (j - r) * 2 ^ r * 4 ^ (u - 1 - r) := by rw [Nat.mul_add]
      _ = (j - r) * (3 * r + 8) * 2 ^ r * P + (j - r) * 2 ^ (2 * (u - 1) - r) := by
          congr 1
          · calc (j - r) * 2 ^ r * ((3 * r + 8) * P)
                = ((j - r) * 2 ^ r * (3 * r + 8)) * P := by rw [← Nat.mul_assoc]
              _ = ((j - r) * (3 * r + 8) * 2 ^ r) * P := by
                  congr 1; rw [Nat.mul_assoc, Nat.mul_comm (2 ^ r), ← Nat.mul_assoc]
          · rw [h4r, Nat.mul_assoc, h2r]
  have hS1 := finSum_S1_exact j
  have hj2u : j ≤ 2 * (u - 1) := by omega
  have hS2 := finSum_j_sub_r_pow2_down (2 * (u - 1)) j hj2u
  rw [← hP_pow2] at hS2
  have h2rem : 2 ^ (2 * (u - 1) + 1 - j) = 2 * 4 ^ (u - 1 - j) * 2 ^ j := by
    have h4 : 4 ^ (u - 1 - j) = 2 ^ (2 * (u - 1 - j)) := by rw [Nat.pow_mul]
    rw [h4]
    calc 2 ^ (2 * (u - 1) + 1 - j)
        = 2 ^ (1 + 2 * (u - 1 - j) + j) := by congr 1; omega
      _ = 2 ^ (1 + 2 * (u - 1 - j)) * 2 ^ j := by rw [Nat.pow_add]
      _ = (2 * 2 ^ (2 * (u - 1 - j))) * 2 ^ j := by rw [Nat.pow_add, Nat.pow_one]
  rw [h2rem] at hS2
  have hS1P :
      finSum (fun r => (j - r) * (3 * r + 8) * 2 ^ r) j * P + 2 * 2 ^ j * P + 2 * j * P =
      6 * j * 2 ^ j * P + 2 * P := by
    have := congrArg (· * P) hS1
    simp only [Nat.add_mul] at this
    exact this
  have hlhs :
      2 * ((3 * j + 8) * P + 4 ^ (u - 1 - j)) * 2 ^ j =
      6 * j * 2 ^ j * P + 16 * P * 2 ^ j + 2 * 4 ^ (u - 1 - j) * 2 ^ j := by
    rw [Nat.mul_add, Nat.add_mul]
    congr 1
    calc 2 * ((3 * j + 8) * P) * 2 ^ j
        = (2 * (3 * j + 8)) * P * 2 ^ j := by rw [← Nat.mul_assoc]
      _ = (6 * j + 16) * P * 2 ^ j := by
            have : 2 * (3 * j + 8) = 6 * j + 16 := by omega
            rw [this]
      _ = (6 * j * P + 16 * P) * 2 ^ j := by rw [Nat.add_mul]
      _ = 6 * j * P * 2 ^ j + 16 * P * 2 ^ j := by rw [Nat.add_mul]
      _ = 6 * j * 2 ^ j * P + 16 * P * 2 ^ j := by
          congr 1; rw [Nat.mul_assoc, Nat.mul_comm P (2 ^ j), ← Nat.mul_assoc]
  have hcomm : 2 * 2 ^ j * P = 2 * P * 2 ^ j := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ j) P, ← Nat.mul_assoc]
  have h18 : 18 * P * 2 ^ j = 16 * P * 2 ^ j + 2 * P * 2 ^ j := by
    have : (18 : Nat) * P = 16 * P + 2 * P := by omega
    rw [this, Nat.add_mul]
  change 2 * ((3 * j + 8) * P + 4 ^ (u - 1 - j)) * 2 ^ j =
    finSum (fun r => (j - r) * 2 ^ r * ((3 * r + 8) * P + 4 ^ (u - 1 - r))) j + 18 * P * 2 ^ j
  rw [hsplit]
  omega

/-- Exact finite-`u` total jet-order sum of the optimal taper:
    `sum_{j=0}^{u-1} 2^j * zScaled u j + 2^(u-1) = (6*u + 4) * 4^(u-1) * 2^(u-1)`.
    Equivalently: `sum_{i=0}^{u-1} z_{u-1-i} / 2^i = ((6*u + 4) * 4^(u-1) - 1) / (18 * 4^(u-1))`. -/
theorem theoremA_optimal_taper_total_sum (u : Nat) (hu : u ≥ 1) :
    finSum (fun j => 2 ^ j * zScaled u j) u + 2 ^ (u - 1) =
    (6 * u + 4) * 4 ^ (u - 1) * 2 ^ (u - 1) := by
  unfold zScaled
  let P := 4 ^ (u - 1)
  have hP_pow2 : P = 2 ^ (2 * (u - 1)) := by
    show 4 ^ (u - 1) = 2 ^ (2 * (u - 1))
    rw [Nat.pow_mul]
  have hsplit :
      finSum (fun j => 2 ^ j * ((3 * j + 8) * P + 4 ^ (u - 1 - j))) u =
      (3 * finSum (fun j => j * 2 ^ j) u + 8 * finSum (fun j => 2 ^ j) u) * P +
      finSum (fun j => 2 ^ (2 * (u - 1) - j)) u := by
    rw [Nat.add_mul, ← finSum_mul_left, ← finSum_mul_left,
        ← finSum_mul_right, ← finSum_mul_right, ← finSum_add, ← finSum_add]
    apply finSum_congr
    intro j hj
    have h4j : 4 ^ (u - 1 - j) = 2 ^ (2 * (u - 1 - j)) := by rw [Nat.pow_mul]
    have h2j : 2 ^ j * 2 ^ (2 * (u - 1 - j)) = 2 ^ (2 * (u - 1) - j) := by
      rw [← Nat.pow_add]; congr 1; omega
    calc 2 ^ j * ((3 * j + 8) * P + 4 ^ (u - 1 - j))
        = 2 ^ j * ((3 * j + 8) * P) + 2 ^ j * 4 ^ (u - 1 - j) := by rw [Nat.mul_add]
      _ = (3 * (j * 2 ^ j) * P + 8 * 2 ^ j * P) + 2 ^ (2 * (u - 1) - j) := by
          congr 1
          · calc 2 ^ j * ((3 * j + 8) * P)
                = (3 * j + 8) * 2 ^ j * P := by
                    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ j) (3 * j + 8)]
              _ = (3 * j * 2 ^ j + 8 * 2 ^ j) * P := by rw [Nat.add_mul]
              _ = 3 * j * 2 ^ j * P + 8 * 2 ^ j * P := by rw [Nat.add_mul]
              _ = 3 * (j * 2 ^ j) * P + 8 * 2 ^ j * P := by rw [Nat.mul_assoc 3 j (2 ^ j)]
          · rw [h4j, h2j]
  change finSum (fun j => 2 ^ j * ((3 * j + 8) * P + 4 ^ (u - 1 - j))) u + 2 ^ (u - 1) =
    (6 * u + 4) * P * 2 ^ (u - 1)
  rw [hsplit, finSum_pow2]
  have hr := finSum_r_mul_pow2 u
  have hp1 := Nat.one_le_two_pow (n := u)
  by_cases hu1 : u = 1
  · subst hu1
    simp [P, finSum]
  · have hu2 : u ≤ 2 * (u - 1) := by omega
    have hdown := finSum_pow2_down (2 * (u - 1)) u hu2
    have hpow_rem : 2 ^ (2 * (u - 1) + 1 - u) = 2 ^ (u - 1) := by congr 1; omega
    have hpow_top : 2 ^ (2 * (u - 1) + 1) = 2 * P := by
      rw [Nat.pow_succ, Nat.mul_comm, ← hP_pow2]
    rw [hpow_rem, hpow_top] at hdown
    have hlin : (3 * finSum (fun j => j * 2 ^ j) u + 8 * (2 ^ u - 1)) + 2 = (3 * u + 2) * 2 ^ u := by
      have : (3 * u + 2) * 2 ^ u = 3 * (u * 2 ^ u) + 2 * 2 ^ u := by
        rw [Nat.add_mul, Nat.mul_assoc]
      omega
    have hlinP : (3 * finSum (fun j => j * 2 ^ j) u + 8 * (2 ^ u - 1)) * P + 2 * P =
        (3 * u + 2) * 2 ^ u * P := by
      have h := congrArg (· * P) hlin
      rw [Nat.add_mul] at h
      exact h
    have hrhs : (6 * u + 4) * P * 2 ^ (u - 1) = (3 * u + 2) * 2 ^ u * P := by
      have h2u : 2 ^ u = 2 * 2 ^ (u - 1) := by
        have : u = (u - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [h2u]
      rw [Nat.mul_assoc, Nat.mul_comm P (2 ^ (u - 1)), ← Nat.mul_assoc]
      congr 1
      have : 6 * u + 4 = (3 * u + 2) * 2 := by omega
      rw [this, Nat.mul_assoc]
    omega

/--
**Theorem A (Part 3 — Global Variational Optimality Over ALL Taper Profiles):**
For ANY `u ≥ 1`, ANY nonnegative profile `x : Nat → Nat` (indexed in reverse `j = u - 1 - i`),
and ANY scaled loss bound `Lam`, if at every level `j < u` the profile satisfies
  `2 * x j * 2^j ≤ posSum x j + Lam * 2^j`,
then pointwise `18 * 4^(u-1) * x j ≤ Lam * zScaled u j` for EVERY `j < u`!
Consequently, multiplying by `2^j` and summing over `j = 0..u-1` proves that
`zScaled u` achieves the **GLOBAL MINIMUM LOSS** among ALL possible taper profiles.
-/
theorem theoremA_variational_optimality (u Lam : Nat) (hu : u ≥ 1) (x : Nat → Nat)
    (hbound : ∀ j < u, 2 * x j * 2 ^ j ≤ posSum x j + Lam * 2 ^ j) :
    ∀ j < u, 18 * 4 ^ (u - 1) * x j ≤ Lam * zScaled u j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    let S := 18 * 4 ^ (u - 1)
    have hpos_le : S * posSum x j ≤ Lam * posSum (zScaled u) j := by
      unfold posSum
      rw [← finSum_mul_left, ← finSum_mul_left]
      apply finSum_le_finSum
      intro r hr
      have hrlt : r < u := Nat.lt_trans hr hj
      have ihr := ih r hr hrlt
      calc S * ((j - r) * 2 ^ r * x r)
          = (j - r) * 2 ^ r * (S * x r) := by
              rw [← Nat.mul_assoc, Nat.mul_comm S ((j - r) * 2 ^ r), Nat.mul_assoc]
        _ ≤ (j - r) * 2 ^ r * (Lam * zScaled u r) := Nat.mul_le_mul_left _ ihr
        _ = Lam * ((j - r) * 2 ^ r * zScaled u r) := by
              rw [← Nat.mul_assoc, Nat.mul_comm ((j - r) * 2 ^ r) Lam, Nat.mul_assoc]
    have hbj := hbound j hj
    have hmul := Nat.mul_le_mul_left S hbj
    rw [Nat.mul_add] at hmul
    have hid := theoremA_optimal_taper_identity u j hu hj
    have hidL := congrArg (Lam * ·) hid
    rw [Nat.mul_add] at hidL
    -- Combine: 2 * (S * x j) * 2^j = S * (2 * x j * 2^j) ≤ Lam * posSum (zScaled u) j + S * (Lam * 2^j)
    --        = Lam * (2 * zScaled u j * 2^j) = 2 * (Lam * zScaled u j) * 2^j!
    have hleft : S * (2 * x j * 2 ^ j) = (S * x j) * (2 * 2 ^ j) := by
      calc S * (2 * x j * 2 ^ j)
          = S * (x j * (2 * 2 ^ j)) := by
              congr 1; rw [Nat.mul_comm 2 (x j), Nat.mul_assoc]
        _ = (S * x j) * (2 * 2 ^ j) := by rw [← Nat.mul_assoc]
    have hright : Lam * (2 * zScaled u j * 2 ^ j) = (Lam * zScaled u j) * (2 * 2 ^ j) := by
      calc Lam * (2 * zScaled u j * 2 ^ j)
          = Lam * (zScaled u j * (2 * 2 ^ j)) := by
              congr 1; rw [Nat.mul_comm 2 (zScaled u j), Nat.mul_assoc]
        _ = (Lam * zScaled u j) * (2 * 2 ^ j) := by rw [← Nat.mul_assoc]
    have hSL : S * (Lam * 2 ^ j) = Lam * (S * 2 ^ j) := by
      rw [← Nat.mul_assoc, Nat.mul_comm S Lam, Nat.mul_assoc]
    have hcomb : (S * x j) * (2 * 2 ^ j) ≤ (Lam * zScaled u j) * (2 * 2 ^ j) := by
      rw [← hleft, ← hright, hidL]
      have : S * posSum x j + S * (Lam * 2 ^ j) ≤ Lam * posSum (zScaled u) j + Lam * (S * 2 ^ j) := by
        rw [hSL]; exact Nat.add_le_add_right hpos_le _
      exact Nat.le_trans hmul this
    have h2pos : 2 * 2 ^ j > 0 := Nat.mul_pos (by omega) (Nat.one_le_two_pow)
    exact Nat.le_of_mul_le_mul_right hcomb h2pos

/--
**Theorem A (Part 4 — Sharp Global Lower Bound `Lambda ≥ 6 M / (u + 2/3)`):**
Any taper profile `x` achieving total jet order `sum_{i=0}^{u-1} x_{u-1-i} / 2^i ≥ 2 M`
(encoded without fractions as `finSum (fun j => 2^j * x j) u ≥ 2 * M * 2^(u-1)`)
and level-wise 2-adic loss `≤ Lam` MUST satisfy:
  `36 * M * 4^(u-1) ≤ Lam * ((6 * u + 4) * 4^(u-1) - 1)`
and in particular `36 * M ≤ Lam * (6 * u + 4)` (i.e. `Lam ≥ 6 * M / (u + 2/3)`).
-/
theorem theoremA_global_lower_bound (u M Lam : Nat) (hu : u ≥ 1) (x : Nat → Nat)
    (hbound : ∀ j < u, 2 * x j * 2 ^ j ≤ posSum x j + Lam * 2 ^ j)
    (hjet : 2 * M * 2 ^ (u - 1) ≤ finSum (fun j => 2 ^ j * x j) u) :
    36 * M * 4 ^ (u - 1) ≤ Lam * ((6 * u + 4) * 4 ^ (u - 1) - 1) := by
  have hpt := theoremA_variational_optimality u Lam hu x hbound
  let S := 18 * 4 ^ (u - 1)
  have hsum_le :
      S * finSum (fun j => 2 ^ j * x j) u ≤ Lam * finSum (fun j => 2 ^ j * zScaled u j) u := by
    rw [← finSum_mul_left, ← finSum_mul_left]
    apply finSum_le_finSum
    intro j hj
    calc S * (2 ^ j * x j)
        = 2 ^ j * (S * x j) := by rw [← Nat.mul_assoc, Nat.mul_comm S (2 ^ j), Nat.mul_assoc]
      _ ≤ 2 ^ j * (Lam * zScaled u j) := Nat.mul_le_mul_left _ (hpt j hj)
      _ = Lam * (2 ^ j * zScaled u j) := by rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ j) Lam, Nat.mul_assoc]
  have hjet_S : S * (2 * M * 2 ^ (u - 1)) ≤ S * finSum (fun j => 2 ^ j * x j) u :=
    Nat.mul_le_mul_left S hjet
  have htot := theoremA_optimal_taper_total_sum u hu
  have h4pos : 4 ^ (u - 1) ≥ 1 := Nat.one_le_pow (u - 1) 4 (by omega)
  have hge1 : (6 * u + 4) * 4 ^ (u - 1) ≥ 1 := by
    have : (6 * u + 4) ≥ 1 := by omega
    exact Nat.mul_pos this h4pos
  have hztot : finSum (fun j => 2 ^ j * zScaled u j) u =
      ((6 * u + 4) * 4 ^ (u - 1) - 1) * 2 ^ (u - 1) := by
    have hsub : ((6 * u + 4) * 4 ^ (u - 1) - 1) * 2 ^ (u - 1) + 2 ^ (u - 1) =
        (6 * u + 4) * 4 ^ (u - 1) * 2 ^ (u - 1) := by
      calc ((6 * u + 4) * 4 ^ (u - 1) - 1) * 2 ^ (u - 1) + 2 ^ (u - 1)
          = ((6 * u + 4) * 4 ^ (u - 1) - 1) * 2 ^ (u - 1) + 1 * 2 ^ (u - 1) := by rw [Nat.one_mul]
        _ = ((6 * u + 4) * 4 ^ (u - 1) - 1 + 1) * 2 ^ (u - 1) := (Nat.add_mul _ 1 _).symm
        _ = (6 * u + 4) * 4 ^ (u - 1) * 2 ^ (u - 1) := by congr 1; omega
    omega
  rw [hztot] at hsum_le
  have hcomb : (36 * M * 4 ^ (u - 1)) * 2 ^ (u - 1) ≤
      (Lam * ((6 * u + 4) * 4 ^ (u - 1) - 1)) * 2 ^ (u - 1) := by
    have hlhs : S * (2 * M * 2 ^ (u - 1)) = (36 * M * 4 ^ (u - 1)) * 2 ^ (u - 1) := by
      show 18 * 4 ^ (u - 1) * (2 * M * 2 ^ (u - 1)) = (36 * M * 4 ^ (u - 1)) * 2 ^ (u - 1)
      calc 18 * 4 ^ (u - 1) * (2 * M * 2 ^ (u - 1))
          = (18 * 4 ^ (u - 1) * (2 * M)) * 2 ^ (u - 1) := by rw [← Nat.mul_assoc]
        _ = (36 * M * 4 ^ (u - 1)) * 2 ^ (u - 1) := by
            congr 1
            calc 18 * 4 ^ (u - 1) * (2 * M)
                = 18 * (2 * M) * 4 ^ (u - 1) := by rw [Nat.mul_right_comm]
              _ = 36 * M * 4 ^ (u - 1) := by rw [← Nat.mul_assoc]
    rw [← hlhs, Nat.mul_assoc Lam]
    exact Nat.le_trans hjet_S hsum_le
  exact Nat.le_of_mul_le_mul_right hcomb Nat.one_le_two_pow

/-- Direct verification of OpenAI [12, Appendix D, eq. (D.10)] finite geometric sum:
    `D_t * sum_{j=1}^{k} (j / 2^j) = 2 * D_t - 2 - k` (with `k = a - i`, `D_t = 2^k`),
    written identically in `Nat` as `sum_{j=0}^{k-1} (j + 1) * 2^(k - 1 - j) + k + 2 = 2 * 2^k`. -/
theorem openai_D10_sum_exact (k : Nat) :
    finSum (fun j => (j + 1) * 2 ^ (k - 1 - j)) k + k + 2 = 2 * 2 ^ k := by
  induction k with
  | zero => simp [finSum]
  | succ m ih =>
    rw [finSum_succ]
    have hlast : (m + 1) * 2 ^ (m + 1 - 1 - m) = m + 1 := by simp
    rw [hlast]
    have hscale :
        finSum (fun j => (j + 1) * 2 ^ (m + 1 - 1 - j)) m =
        2 * finSum (fun j => (j + 1) * 2 ^ (m - 1 - j)) m := by
      rw [← finSum_mul_left]
      apply finSum_congr
      intro j hj
      have hexp : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
      rw [hexp, Nat.pow_succ]
      calc (j + 1) * (2 ^ (m - 1 - j) * 2)
          = (j + 1) * (2 * 2 ^ (m - 1 - j)) := by rw [Nat.mul_comm (2 ^ (m - 1 - j)) 2]
        _ = 2 * ((j + 1) * 2 ^ (m - 1 - j)) := by rw [Nat.mul_left_comm]
    rw [hscale, Nat.pow_succ]
    omega

end CauchyHermiteBounds
