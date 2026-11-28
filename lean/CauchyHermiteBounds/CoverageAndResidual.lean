import Std
import CauchyHermiteBounds.GroupOptimumAndChernoff

/-! KOGITEK · BEEF. Finite moment bounds and work counts for the revised paper.
    Imported by CauchyHermiteBounds and checked by Main. Units of work are bit operations. -/
namespace CauchyHermiteBounds

/-- A finite power estimate for the multiplicative moment of independent blocks. -/
theorem stage1_power_bound (m : Nat) (x : Rat) (hx : 0 ≤ x)
    (hs : 2 * (m : Rat) * x ≤ 1) : (1 + x)^m ≤ 1 + 2 * (m : Rat) * x := by
  induction m with
  | zero => simp [Rat.add_zero]
  | succ m ih =>
    have hc : ((m+1 : Nat) : Rat) = (m : Rat) + 1 := by simp
    rw [hc] at hs ⊢
    have hm : 2 * (m : Rat) * x ≤ 1 := by grind
    have h1 : 0 ≤ 1 + x := by grind
    have h2 := Rat.mul_le_mul_of_nonneg_right (ih hm) h1
    have h3 := Rat.mul_le_mul_of_nonneg_right hm hx
    rw [Rat.pow_succ]
    grind

/-- The normalized moment bound, including diagonal collisions and the missing identity
    of an elliptic-curve population. The strict slack is used before choosing a seed. -/
theorem stage1_moment_budget (m : Nat) (e x diagonal pop : Rat)
    (he : 1 ≤ e) (hx : 0 ≤ x) (hpop0 : 0 ≤ pop)
    (hq : 64 * e * e * (m : Rat) * x ≤ 1)
    (hd : 8 * e * diagonal ≤ 1) (hp : 8 * e * (pop - 1) ≤ 1) :
    16 * e * (diagonal + pop * (1+x)^m + 4*e*((1+x)^m-1) - 1) ≤ 7 := by
  have hm := Rat.natCast_nonneg (a := m)
  have hm0 := Rat.mul_nonneg hm hx
  have he0 : 0 ≤ e := by grind
  have hem : e * ((m : Rat)*x) ≥ (m : Rat)*x := by
    have := Rat.mul_le_mul_of_nonneg_right he hm0
    grind
  have heem := Rat.mul_le_mul_of_nonneg_left hem he0
  have hsmall : 2 * (m : Rat) * x ≤ 1 := by grind
  have hA := stage1_power_bound m x hx hsmall
  have hpop : pop ≤ 2 := by
    by_cases h : pop ≤ 2
    · exact h
    have hbad : 1 ≤ pop - 1 := by grind
    have := Rat.mul_le_mul_of_nonneg_left hbad he0
    grind
  have hAp := Rat.mul_le_mul_of_nonneg_left hA hpop0
  have hAe := Rat.mul_le_mul_of_nonneg_left hA he0
  have hpm := Rat.mul_le_mul_of_nonneg_right hpop hm0
  have hpme := Rat.mul_le_mul_of_nonneg_left hpm he0
  have hApe := Rat.mul_le_mul_of_nonneg_left hAp he0
  have hAee := Rat.mul_le_mul_of_nonneg_left hAe he0
  grind

/-- Physical block-size conditions imply a strict bound on the normalized potential.
    Rat is intentional: q = n T/p and its m-th power need not be integers. -/
theorem stage1_block_parameters (m : Nat) (e g n q mu : Rat)
    (he : 1 ≤ e) (hg : 0 < g) (hn : 0 < n) (hq : 0 < q) (hmu : 0 < mu)
    (hpopulation : g ≤ n + 1) (hlarge : 8 * e ≤ n)
    (hblock : 64 * e * e * (m : Rat) ≤ q) (hdiagonal : 8 * e * g ≤ mu) :
    2*e*((g/mu) + (g/n)*(1+1/q)^m + 4*e*((1+1/q)^m - 1) - 1) < 1 := by
  have xq := Rat.div_mul_cancel (a := 1) (by grind : q ≠ 0)
  have dn := Rat.div_mul_cancel (a := g) (by grind : n ≠ 0)
  have dm := Rat.div_mul_cancel (a := g) (by grind : mu ≠ 0)
  have he0 : 0 ≤ e := by grind
  have xp : 0 ≤ 1/q := by
    apply Rat.le_of_mul_le_mul_right (c := q) _ hq
    grind
  have pop0 : 0 ≤ g/n := by
    apply Rat.le_of_mul_le_mul_right (c := n) _ hn
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_right hblock xp
  have h2 : 8 * e * (g/mu) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right (c := mu) _ hmu
    grind
  have h3 : 8 * e * (g/n - 1) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right (c := n) _ hn
    have bound := Rat.mul_le_mul_of_nonneg_left hpopulation he0
    calc
      8*e*(g/n-1)*n = 8*e*((g/n)*n-n) := by grind only
      _ = 8*e*(g-n) := by rw [dn]
      _ ≤ 1*n := by grind
  have hh := stage1_moment_budget m e (1/q) (g/mu) (g/n) he xp pop0 (by grind) h2 h3
  grind

private theorem rational_square_nonneg (w : Rat) : 0 ≤ w*w := by
  rcases Rat.le_total (a := 0) (b := w) with h | h
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -w := by grind
    have hsq := Rat.mul_nonneg hneg hneg
    grind

/-- Cauchy--Schwarz and the normalized rational potential imply coverage for a selected seed.
    z = W/mu, c = g C/mu^2, density = |D|/g. -/
theorem stage1_selected_density (e z c density : Rat) (he : 2 ≤ e) (hc : 0 ≤ c)
    (hcs : z*z ≤ c*density)
    (hpotential : 2*e*(c + 4*e*(z-1)^2 - 1) < 1) :
    e*(1-density) < 1 := by
  by_cases h : e*(1-density) < 1
  · exact h
  have he0 : 0 ≤ e := by grind
  have hbad : e*density ≤ e-1 := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hbad hc
  have h2 := Rat.mul_le_mul_of_nonneg_left hcs he0
  have hcmp : e*(z*z) ≤ (e-1)*c := by grind
  have hc2 := Rat.mul_le_mul_of_nonneg_left hcmp (show 0 ≤ 2*e by grind)
  have hp2 := Rat.mul_lt_mul_of_pos_left hpotential (show 0 < e-1 by grind)
  have hs1 := Rat.mul_nonneg he0 (rational_square_nonneg (2*e*(z-1)+1))
  have pos := Rat.mul_nonneg (Rat.mul_nonneg he0 he0) (show 0 ≤ 2*e-3 by grind)
  have hs2 := Rat.mul_nonneg pos (rational_square_nonneg (z-1))
  grind

def sumRat (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => sumRat f n + f n

private theorem sumRat_linear (f g : Nat → Rat) (c : Rat) (n : Nat) :
    sumRat (fun i => f i + c*g i) n = sumRat f n + c*sumRat g n := by
  induction n with
  | zero => simp [sumRat]; grind
  | succ n ih => simp only [sumRat, ih]; grind

private theorem sumRat_below (n : Nat) (hn : 0 < n) (f : Nat → Rat) (b : Rat)
    (h : sumRat f n ≤ (n : Rat)*b) : ∃ i < n, f i ≤ b := by
  by_cases hgood : ∃ i < n, f i ≤ b
  · exact hgood
  have hall : ∀ k, k ≤ n → (k : Rat)*b ≤ sumRat f k := by
    intro k
    induction k with
    | zero => intro; simp [sumRat]
    | succ k ih =>
      intro hk
      have hprev := ih (show k ≤ n by omega)
      have hstrict : b < f k := by
        by_cases hfb : f k ≤ b
        · exact False.elim (hgood ⟨k, by omega, hfb⟩)
        · grind
      simp only [sumRat]
      grind
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hl := hall k (by omega)
  have hlast : b < f k := by
    by_cases hfb : f k ≤ b
    · exact False.elim (hgood ⟨k, by omega, hfb⟩)
    · grind
  simp only [sumRat] at h
  grind

/-- A finite collection of seeds satisfying the two published moment estimates has a
    seed with the required sumset density. The inequalities on q and mu are independent. -/
theorem stage1_coverage_from_moments (m seeds : Nat) (hs : 0 < seeds)
    (e g n q mu : Rat) (he : 2 ≤ e) (hg : 0 < g) (hn : 0 < n) (hq : 0 < q)
    (hmu : 0 < mu) (hpopulation : g ≤ n+1) (hlarge : 8*e ≤ n)
    (hblock : 64*e*e*(m : Rat) ≤ q) (hdiagonal : 8*e*g ≤ mu)
    (z collision density : Nat → Rat)
    (hc : ∀ i < seeds, 0 ≤ collision i)
    (hcs : ∀ i < seeds, (z i)*(z i) ≤ collision i * density i)
    (hcollision : sumRat collision seeds ≤ (seeds : Rat)*(g/mu + (g/n)*(1+1/q)^m))
    (hvariance : sumRat (fun i => (z i-1)^2) seeds ≤ (seeds : Rat)*((1+1/q)^m-1)) :
    ∃ i < seeds, e*(1-density i) < 1 := by
  let upper := g/mu + (g/n)*(1+1/q)^m + 4*e*((1+1/q)^m-1)
  have hupper : 2*e*(upper-1) < 1 :=
    stage1_block_parameters m e g n q mu (by grind) hg hn hq hmu hpopulation hlarge hblock hdiagonal
  have hv := Rat.mul_le_mul_of_nonneg_left hvariance (show 0 ≤ 4*e by grind)
  have hsum : sumRat (fun i => collision i + (4*e)*(z i-1)^2) seeds ≤ (seeds : Rat)*upper := by
    rw [sumRat_linear collision (fun i => (z i-1)^2) (4*e) seeds]
    dsimp [upper]
    grind
  obtain ⟨i, hi, havg⟩ := sumRat_below seeds hs _ upper hsum
  have hscale := Rat.mul_le_mul_of_nonneg_left havg (show 0 ≤ 2*e by grind)
  exact ⟨i, hi, stage1_selected_density e (z i) (collision i) (density i) he (hc i hi)
    (hcs i hi) (by grind)⟩

/-- Occurrences of residue j in the half-open prefix [0,n) of a cyclic label list. -/
def cyclicPrefix (r j n : Nat) : Nat := (n + (r-1-j)) / r

theorem cyclic_label_prefix (r j n : Nat) (hr : 0 < r) (hj : j < r) :
    cyclicPrefix r j n = n/r + (if j < n%r then 1 else 0) := by
  have hrem := Nat.mod_lt n hr
  have split := Nat.div_add_mod n r
  have h : n+(r-1-j) = r*(n/r)+(n%r + (r-1-j)) := by omega
  unfold cyclicPrefix
  rw [h, Nat.mul_add_div hr]
  by_cases hhit : j < n%r
  · rw [ite_eq_left hhit]
    have lo : 1 ≤ (n%r + (r-1-j))/r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
    have hi : (n%r + (r-1-j))/r < 2 := (Nat.div_lt_iff_lt_mul hr).mpr (by omega)
    omega
  · rw [ite_eq_right hhit, Nat.div_eq_of_lt (show n%r+(r-1-j) < r by omega)]

private theorem cyclic_count_realizes (r j n : Nat) (hr : 0 < r) (hj : j < r) :
    sumFin n (fun i => if i%r = j then 1 else 0) = cyclicPrefix r j n := by
  induction n with
  | zero =>
    simp only [sumFin, cyclic_label_prefix r j 0 hr hj]
    simp
  | succ n ih =>
    simp only [sumFin, ih, cyclic_label_prefix r j n hr hj, cyclic_label_prefix r j (n+1) hr hj]
    have hrem := Nat.mod_lt n hr
    have hsplit := Nat.div_add_mod n r
    have hex : n+1 = r*(n/r)+(n%r+1) := by omega
    rw [hex, Nat.mul_add_div hr, Nat.mul_add_mod]
    by_cases wrap : n%r+1 = r
    · rw [wrap]
      simp [Nat.div_self hr]
      split <;> split <;> omega
    · have small : n%r+1 < r := by omega
      rw [Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
      simp only [Nat.add_zero]
      split <;> split <;> split <;> omega

/-- Sorting the terminals of a lookup by left class makes each class a contiguous
    interval. Its count of a fixed right label is at most the ceiling of len/r. -/
theorem terminal_interval_load (r j start len : Nat) (hr : 0 < r) (hj : j < r) :
    sumFin (start+len) (fun i => if i%r = j then 1 else 0) -
      sumFin start (fun i => if i%r = j then 1 else 0) ≤ (len+r-1)/r := by
  rw [cyclic_count_realizes _ _ _ hr hj, cyclic_count_realizes _ _ _ hr hj]
  have hdiv := Nat.div_add_mod (len+r-1) r
  have hrem := Nat.mod_lt (len+r-1) hr
  have h : start+len+(r-1-j) ≤ (start+(r-1-j))+((len+r-1)/r)*r := by
    rw [Nat.mul_comm ((len+r-1)/r) r]
    omega
  have hd := Nat.div_le_div_right (c := r) h
  rw [Nat.add_mul_div_right _ _ hr] at hd
  apply Nat.sub_le_of_le_add
  simpa only [cyclicPrefix, Nat.add_comm ((len+r-1)/r)] using hd


theorem terminal_full_cycles (r j cycles : Nat) (hr : 0 < r) (hj : j < r) :
    cyclicPrefix r j (r*cycles) = cycles := by
  rw [cyclic_label_prefix r j _ hr hj]
  simp [Nat.mul_div_cancel_left _ hr]

private theorem sumFin_constant (n c : Nat) : sumFin n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin, ih, Nat.succ_mul]

private theorem sumFin_cap (n cap : Nat) (f : Nat → Nat) (h : ∀ i < n, f i ≤ cap) :
    sumFin n f ≤ n*cap := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    simp only [sumFin, Nat.succ_mul]; omega

/-- A coordinate contains s complete labels. Each label occurs cycles times
    in the padded lookup. Summing their actual prefix counts gives a cell weight. -/
theorem residual_uniform_cell (r s cycles : Nat) (hr : 0 < r) (label : Nat → Nat)
    (valid : ∀ i < s, label i < r) :
    sumFin s (fun i => sumFin (r*cycles) (fun k => if k%r = label i then 1 else 0)) =
      s*cycles := by
  calc
    _ = sumFin s (fun _ => cycles) := sumFin_congr (fun i hi =>
      (cyclic_count_realizes r (label i) (r*cycles) hr (valid i hi)).trans
        (terminal_full_cycles r (label i) cycles hr (valid i hi)))
    _ = _ := sumFin_constant _ _

/-- The weight of a pair of label buckets is bounded by the sum over its actual cells. -/
theorem residual_bucket_load (q w : Nat) (edge : Nat → Nat → Nat)
    (bound : ∀ i < q, ∀ j < q, edge i j ≤ w) :
    sumFin q (fun i => sumFin q (edge i)) ≤ q*(q*w) := by
  apply sumFin_cap
  intro i hi
  exact sumFin_cap q w (edge i) (bound i hi)

/-- Sum of bit operations for one digit tuple. Entry costs occur once per query. -/
def digitWork (fixed queries : Nat) (entryCost : Nat → Nat) : Nat :=
  fixed + sumFin queries entryCost

/-- Full residual reconstruction, including per-term overhead, all digit tuples,
    work in the scalar contraction and each stopped-tensor query. -/
theorem residual_work_bound (terms digits queries fixed entry reconstruct setup : Nat)
    (termCost : Nat → Nat) (scalar : Nat → Nat → Nat)
    (requests : Nat → Nat → Nat) (cost : Nat → Nat → Nat → Nat)
    (ht : ∀ i < terms, termCost i ≤ reconstruct)
    (hs : ∀ i < terms, ∀ j < digits, scalar i j ≤ fixed)
    (hq : ∀ i < terms, ∀ j < digits, requests i j ≤ queries)
    (he : ∀ i < terms, ∀ j < digits, ∀ k < requests i j, cost i j k ≤ entry) :
    setup + sumFin terms (fun i => termCost i +
      sumFin digits (fun j => digitWork (scalar i j) (requests i j) (cost i j))) ≤
      setup + terms*(reconstruct + digits*(fixed + queries*entry)) := by
  apply Nat.add_le_add_left
  apply sumFin_cap
  intro i hi
  apply Nat.add_le_add (ht i hi)
  apply sumFin_cap
  intro j hj
  apply Nat.add_le_add (hs i hi j hj)
  exact Nat.le_trans (sumFin_cap _ entry _ (he i hi j hj))
    (Nat.mul_le_mul_right entry (hq i hi j hj))

/-- Direct entry evaluation at a stopped core. The assignment cost includes every
    local tensor and its creation-precision arithmetic. -/
theorem stopped_entry_direct_bound (edges cap decode : Nat) (work : Nat → Nat)
    (bound : ∀ a < 2^edges, work a ≤ cap) :
    decode + sumFin (2^edges) work ≤ decode + 2^edges*cap :=
  Nat.add_le_add_left (sumFin_cap _ cap _ bound) decode

/-- Exact strict test against 2^(b/2), including odd bit lengths. -/
theorem residual_strict_budget (b total upper : Nat) (h : total ≤ upper)
    (budget : upper*upper < 2^b) : total*total < 2^b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul h h) budget

/-- Maximum admissible entry work in an affine complete cost A + C*T.
    Squaring the integer cost handles both parities of b. -/
theorem entry_budget_iff (a c t cap : Nat) (hc : 0 < c) (ha : a ≤ cap) :
    a+c*t ≤ cap ↔ t ≤ (cap-a)/c := by
  rw [Nat.le_div_iff_mul_le hc, Nat.mul_comm t c]
  omega

/-- Iterations, pinned prefixes and fixed translation tests are all multiplicative.
    The preparation argument covers the work outside those batches. -/
theorem full_batch_work (rounds prefixes translations cap preparation : Nat)
    (work : Nat → Nat → Nat → Nat)
    (h : ∀ i < rounds, ∀ j < prefixes, ∀ z < translations, work i j z ≤ cap) :
    preparation + sumFin rounds (fun i => sumFin prefixes (fun j =>
      sumFin translations (work i j))) ≤ preparation + rounds*(prefixes*(translations*cap)) := by
  apply Nat.add_le_add_left
  apply sumFin_cap
  intro i hi
  apply sumFin_cap
  intro j hj
  exact sumFin_cap _ cap _ (h i hi j hj)

/-- The entire lookup address space can be extended to a multiple of the period
    with fewer than one period of extra ports. -/
theorem padded_width (k period : Nat) (hp : 0 < period) :
    k ≤ period*((k+period-1)/period) ∧ period*((k+period-1)/period) < k+period := by
  have hdiv := Nat.div_add_mod (k+period-1) period
  have hrem := Nat.mod_lt (k+period-1) hp
  omega

/-- One scalar continuation of a stopped core, with variable child sizes.
    The leaf assignment cost includes evaluating inherited packet tensors. -/
theorem stopped_continuation_work (branches leafEdges cap setup overhead : Nat)
    (edges extra : Nat → Nat) (work : Nat → Nat → Nat)
    (hsize : ∀ i < branches, edges i ≤ leafEdges)
    (hextra : ∀ i < branches, extra i ≤ overhead)
    (hwork : ∀ i < branches, ∀ a < 2^(edges i), work i a ≤ cap) :
    setup + sumFin branches (fun i => extra i + sumFin (2^(edges i)) (work i)) ≤
      setup + branches*(overhead + 2^leafEdges*cap) := by
  apply Nat.add_le_add_left
  apply sumFin_cap
  intro i hi
  apply Nat.add_le_add (hextra i hi)
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (hsize i hi)
  exact Nat.le_trans (sumFin_cap _ cap _ (hwork i hi)) (Nat.mul_le_mul_right cap hpow)


private theorem sumRat_nonneg (f : Nat → Rat) (n : Nat) (hf : ∀ i < n, 0 ≤ f i) :
    0 ≤ sumRat f n := by
  induction n with
  | zero => simp [sumRat]
  | succ n ih =>
    have hp := ih (fun i hi => hf i (by omega))
    have hn := hf n (by omega)
    simp only [sumRat]
    grind

private theorem centered_sum (f : Nat → Rat) (a : Rat) (n : Nat) :
    sumRat (fun i => (f i-a)^2) n =
      sumRat (fun i => (f i)^2) n - 2*a*sumRat f n + (n : Rat)*a^2 := by
  induction n with
  | zero => simp [sumRat]; grind
  | succ n ih =>
    simp only [sumRat, ih]
    have hc : ((n+1 : Nat) : Rat) = (n : Rat)+1 := by simp
    rw [hc]
    grind

/-- Finite Cauchy--Schwarz on the attained support, for normalized tuple masses. -/
theorem stage1_count_cauchy (f : Nat → Rat) (n : Nat) :
    (sumRat f n)^2 ≤ (n : Rat)*sumRat (fun i => (f i)^2) n := by
  cases n with
  | zero => simp [sumRat]; decide
  | succ n =>
    let d : Rat := (n+1 : Nat)
    let a := sumRat f (n+1)/d
    have hd0 : 0 < d := by
      have hn := Rat.natCast_nonneg (a := n)
      dsimp [d]; simp; grind
    have had : a*d = sumRat f (n+1) := Rat.div_mul_cancel (by grind : d ≠ 0)
    have h := sumRat_nonneg (fun i => (f i-a)^2) (n+1) (by
      intro i _
      simpa [Rat.pow_succ] using rational_square_nonneg (f i-a))
    rw [centered_sum] at h
    change 0 ≤ sumRat (fun i => (f i)^2) (n+1) - 2*a*sumRat f (n+1) + d*a^2 at h
    have hx := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ d by grind)
    change (sumRat f (n+1))^2 ≤ d*sumRat (fun i => (f i)^2) (n+1)
    calc
      _ = d * (2*a*sumRat f (n+1)-d*a^2) := by rw [← had]; grind only
      _ ≤ _ := by grind

/-- Start with tuple masses d_s(x)/mu indexed over the attained support of each seed.
    Only the two averaged estimates are inputs; the support inequality follows in Lean. -/
theorem stage1_coverage_from_counts (m seeds : Nat) (hs : 0 < seeds)
    (e g n q mu : Rat) (he : 2 ≤ e) (hg : 0 < g) (hn : 0 < n) (hq : 0 < q)
    (hmu : 0 < mu) (hpopulation : g ≤ n+1) (hlarge : 8*e ≤ n)
    (hblock : 64*e*e*(m : Rat) ≤ q) (hdiagonal : 8*e*g ≤ mu)
    (support : Nat → Nat) (mass : Nat → Nat → Rat)
    (hcollision : sumRat (fun i => g*sumRat (fun j => (mass i j)^2) (support i)) seeds ≤
      (seeds : Rat)*(g/mu + (g/n)*(1+1/q)^m))
    (hvariance : sumRat (fun i => (sumRat (mass i) (support i)-1)^2) seeds ≤
      (seeds : Rat)*((1+1/q)^m-1)) :
    ∃ i < seeds, e*(1-(support i : Rat)/g) < 1 := by
  apply stage1_coverage_from_moments m seeds hs e g n q mu he hg hn hq hmu hpopulation
    hlarge hblock hdiagonal (fun i => sumRat (mass i) (support i))
    (fun i => g*sumRat (fun j => (mass i j)^2) (support i))
    (fun i => (support i : Rat)/g)
  · intro i _
    apply Rat.mul_nonneg (by grind)
    apply sumRat_nonneg
    intro j _
    simpa [Rat.pow_succ] using rational_square_nonneg (mass i j)
  · intro i _
    have hcs := stage1_count_cauchy (mass i) (support i)
    have hd := Rat.div_mul_cancel (a := (support i : Rat)) (by grind : g ≠ 0)
    calc
      _ = (sumRat (mass i) (support i))^2 := by grind only
      _ ≤ _ := hcs
      _ = _ := by
        calc
          _ = (((support i : Rat)/g)*g)*sumRat (fun j => (mass i j)^2) (support i) := by rw [hd]
          _ = _ := by grind only
  · exact hcollision
  · exact hvariance

/-- Rounding T=ceil(p*q/n) preserves the mass requirement and the hash interval limit. -/
theorem stage1_interval_rounding (p q n : Nat) (hn : 0 < n) (hq : q ≤ n) :
    let width := (p*q+n-1)/n
    p*q ≤ n*width ∧ width ≤ p := by
  dsimp
  obtain ⟨hlo, hhi⟩ := padded_width (p*q) n hn
  refine ⟨hlo, ?_⟩
  have hpq := Nat.mul_le_mul_left p hq
  have h : n*((p*q+n-1)/n) < n*(p+1) := by
    rw [Nat.mul_succ, Nat.mul_comm n p]
    omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h)

/-- The complete affine budget beats the square-root benchmark exactly up to the
    stated entry cap, including equality boundaries and odd sizes. -/
theorem residual_bit_threshold_iff (b a c t : Nat) (hc : 0 < c)
    (ha : a ≤ (2^b-1).sqrt) :
    (a+c*t)*(a+c*t) < 2^b ↔ t ≤ ((2^b-1).sqrt-a)/c := by
  let cap := (2^b-1).sqrt
  have hp : 0 < 2^b := Nat.pow_pos (by decide)
  have hlo := Nat.sqrt_le (2^b-1)
  have hhi := Nat.lt_succ_sqrt (2^b-1)
  have test : (a+c*t)*(a+c*t) < 2^b ↔ a+c*t ≤ cap := by
    constructor
    · intro h
      by_cases hgood : a+c*t ≤ cap
      · exact hgood
      exfalso
      have hs : cap+1 ≤ a+c*t := by omega
      have hh := Nat.mul_le_mul hs hs
      change 2^b-1 < (cap+1)*(cap+1) at hhi
      omega
    · intro h
      have hh := Nat.mul_le_mul h h
      change cap*cap ≤ 2^b-1 at hlo
      omega
  exact test.trans (entry_budget_iff a c t cap hc ha)

end CauchyHermiteBounds
