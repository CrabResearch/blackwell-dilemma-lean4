import Mathlib

/-!
# When More Payoff Information Hurts

Finite signal laws are row-stochastic kernels. Posteriors at null messages are
set to the prior, so no full-support assumption enters any of the comparisons.
All precisions and depths in the calculus statements are real.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace Proofs.Blackwell.BW_A1

/-! ## 2. Binary reports and terminal payoffs (P1–P4) -/

theorem forward_flip {p q : ℝ} (hp : 1 / 2 ≤ p) (hpq : p < q) (_hq : q ≤ 1) :
    let a := (q - p) / (2 * q - 1)
    (0 ≤ a ∧ a ≤ 1 / 2) ∧ q * (1 - a) + (1 - q) * a = p := by
  have hd : 0 < 2 * q - 1 := by linarith
  refine ⟨⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).2 (by linarith)⟩, ?_⟩
  rw [show ∀ d : ℝ, q * (1 - d) + (1 - q) * d = q - (2 * q - 1) * d by intro d; ring,
    mul_div_cancel₀ _ hd.ne']
  ring

def agreement (p x y : ℝ) : ℝ :=
  (p * x + (1 - p) * y + (1 - p) * (1 - x) + p * (1 - y)) / 2

theorem reverse_ceiling {p x y : ℝ} (hp : 1 / 2 ≤ p) (hx : x ≤ 1) (hy : 0 ≤ y) :
    agreement p x y = 1 / 2 + (p - 1 / 2) * (x - y) ∧ agreement p x y ≤ p := by
  have e : agreement p x y = 1 / 2 + (p - 1 / 2) * (x - y) := by unfold agreement; ring
  refine ⟨e, ?_⟩
  rw [e]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 1 - (x - y) by linarith)]

theorem strict_report_comparison {p q : ℝ} (hp : 1 / 2 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    (∃ a ∈ Icc (0 : ℝ) (1 / 2), q * (1 - a) + (1 - q) * a = p) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, agreement p x y < q :=
  ⟨⟨_, forward_flip hp hpq hq⟩, fun _ hx _ hy =>
    (reverse_ceiling hp hx.2 hy.1).2.trans_lt hpq⟩

def terminal (l h p : ℝ) := p * l + (1 - p) * h

theorem reversal {p q l h : ℝ} (hpq : p < q) (hl : l < h) :
    (agreement q 1 0 - agreement p 1 0 = q - p ∧ 0 < q - p) ∧
    terminal l h p - terminal l h q = (q - p) * (h - l) ∧
    terminal h l q - terminal h l p = (q - p) * (h - l) ∧
    0 < (q - p) * (h - l) := by
  refine ⟨⟨?_, sub_pos.mpr hpq⟩, ?_, ?_, mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hl)⟩ <;>
    simp only [agreement, terminal] <;> ring

/-! ## 3.1. Finite experiments -/

/-- A contingent plan has a coordinate only at histories with an available move.
The same index set works in every experiment, even for a terminal root. -/
abbrev Plan {H M : Type*} (moves : H → Finset M) :=
  (i : {h // (moves h).Nonempty}) → ↥(moves i.val)

theorem plan_menu {H M : Type*} [Fintype H] (moves : H → Finset M) :
    Finite (Plan moves) ∧ Nonempty (Plan moves) ∧
    (∀ root, moves root = ∅ → ¬ (moves root).Nonempty) := by
  classical
  refine ⟨by unfold Plan; infer_instance, ⟨fun i => ⟨i.property.choose, i.property.choose_spec⟩⟩,
    fun root he => ?_⟩
  simp [he]

section Signals
variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]

def Simplex (Θ : Type*) [Fintype Θ] : Set (Θ → ℝ) :=
  {μ | (∀ θ, 0 ≤ μ θ) ∧ ∑ θ, μ θ = 1}

def avg (u μ : Θ → ℝ) : ℝ := ∑ θ, μ θ * u θ

theorem avg_mix (u r t : Θ → ℝ) (a b : ℝ) :
    avg u (a • r + b • t) = a * avg u r + b * avg u t := by
  simp only [avg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    add_mul, mul_assoc, Finset.sum_add_distrib]

def IsManager (v : A → Θ → ℝ) (a : (Θ → ℝ) → A) : Prop :=
  ∀ μ ∈ Simplex Θ, ∀ b, avg (v b) μ ≤ avg (v (a μ)) μ

def g (u : A → Θ → ℝ) (a : (Θ → ℝ) → A) (μ : Θ → ℝ) : ℝ := avg (u (a μ)) μ

/-- On a finite menu a fixed linear order resolves all ties. The choice rule
is a single function of beliefs, shared by every signal law. -/
theorem ordered_manager_exists [Fintype A] [Nonempty A] [LinearOrder A]
    (v : A → Θ → ℝ) :
    ∃ a : (Θ → ℝ) → A, IsManager v a ∧
      ∀ μ ∈ Simplex Θ, ∀ b, avg (v b) μ = avg (v (a μ)) μ → a μ ≤ b := by
  classical
  let best (μ : Θ → ℝ) := Finset.univ.filter fun b => ∀ c, avg (v c) μ ≤ avg (v b) μ
  have hne (μ : Θ → ℝ) : (best μ).Nonempty := by
    obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image Finset.univ
      (fun c => avg (v c) μ) Finset.univ_nonempty
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, fun c => hmax c (Finset.mem_univ c)⟩⟩
  let a := fun μ => (best μ).min' (hne μ)
  have hmax (μ : Θ → ℝ) (c : A) : avg (v c) μ ≤ avg (v (a μ)) μ :=
    (Finset.mem_filter.mp ((best μ).min'_mem (hne μ))).2 c
  refine ⟨a, fun μ _ => hmax μ, ?_⟩
  intro μ _ b he
  exact (best μ).min'_le b (Finset.mem_filter.mpr
    ⟨Finset.mem_univ b, fun c => (hmax μ c).trans_eq he.symm⟩)

theorem simplex_convex : Convex ℝ (Simplex Θ) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

structure Experiment (Θ Y : Type*) [Fintype Y] where
  law : Θ → Y → ℝ
  row : ∀ θ, law θ ∈ Simplex Y

def garble (π : Experiment Θ Y) (G : Experiment Y Z) : Experiment Θ Z where
  law θ z := ∑ y, π.law θ y * G.law y z
  row θ := by
    constructor
    · exact fun z => Finset.sum_nonneg fun y _ => mul_nonneg ((π.row θ).1 y) ((G.row y).1 z)
    · rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (G.row _).2, mul_one, (π.row θ).2]

def mass (μ : Θ → ℝ) (π : Experiment Θ Y) (y : Y) := ∑ θ, μ θ * π.law θ y

def post (μ : Θ → ℝ) (π : Experiment Θ Y) (y : Y) (θ : Θ) :=
  if 0 < mass μ π y then μ θ * π.law θ y / mass μ π y else μ θ

def value (f : (Θ → ℝ) → ℝ) (μ : Θ → ℝ) (π : Experiment Θ Y) :=
  ∑ y, mass μ π y * f (post μ π y)

variable {μ : Θ → ℝ}

theorem mass_nonneg (hμ : μ ∈ Simplex Θ) (π : Experiment Θ Y) (y : Y) :
    0 ≤ mass μ π y :=
  Finset.sum_nonneg fun θ _ => mul_nonneg (hμ.1 θ) ((π.row θ).1 y)

theorem mass_simplex (hμ : μ ∈ Simplex Θ) (π : Experiment Θ Y) :
    mass μ π ∈ Simplex Y := by
  refine ⟨mass_nonneg hμ π, ?_⟩
  unfold mass
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, (π.row _).2, mul_one, hμ.2]

theorem bayes (hμ : μ ∈ Simplex Θ) (π : Experiment Θ Y) (y : Y) (θ : Θ) :
    mass μ π y * post μ π y θ = μ θ * π.law θ y := by
  unfold post
  split_ifs with h
  · field_simp
  · have h0 := le_antisymm (not_lt.mp h) (mass_nonneg hμ π y)
    rw [h0, zero_mul]
    exact le_antisymm (mul_nonneg (hμ.1 θ) ((π.row θ).1 y))
      ((Finset.single_le_sum (f := fun i => μ i * π.law i y)
        (fun i _ => mul_nonneg (hμ.1 i) ((π.row i).1 y)) (Finset.mem_univ θ)).trans h0.le)

theorem post_simplex (hμ : μ ∈ Simplex Θ) (π : Experiment Θ Y) (y : Y) :
    post μ π y ∈ Simplex Θ := by
  by_cases h : 0 < mass μ π y
  · constructor
    · intro θ
      rw [post, ite_eq_left h]
      exact div_nonneg (mul_nonneg (hμ.1 θ) ((π.row θ).1 y)) h.le
    · simp only [post, ite_eq_left h, ← Finset.sum_div]
      exact div_self h.ne'
  · simpa only [show post μ π y = μ by funext i; simp [post, h]] using hμ

omit [Fintype Θ] in
/-- A state-independent observation can be simulated by ignoring any input. -/
theorem simulate_state_independent (π : Experiment Θ Y) {q : Z → ℝ} (hq : q ∈ Simplex Z) :
    ∃ G : Experiment Y Z, ∀ θ, (garble π G).law θ = q := by
  refine ⟨⟨fun _ => q, fun _ => hq⟩, fun θ => ?_⟩
  funext z
  simp only [garble, ← Finset.sum_mul, (π.row θ).2, one_mul]

/-- The barycenter of the induced posterior law is the prior. -/
theorem posterior_mean (hμ : μ ∈ Simplex Θ) (π : Experiment Θ Y) :
    ∑ y, mass μ π y • post μ π y = μ := by
  funext θ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bayes hμ,
    ← Finset.mul_sum, (π.row θ).2, mul_one]

theorem coarse_mass (μ : Θ → ℝ) (π : Experiment Θ Y) (G : Experiment Y Z) (z : Z) :
    mass μ (garble π G) z = ∑ y, mass μ π y * G.law y z := by
  simp only [mass, garble, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem conditional_average (hμ : μ ∈ Simplex Θ) (π : Experiment Θ Y) (G : Experiment Y Z)
    (z : Z) (hz : 0 < mass μ (garble π G) z) :
    post μ (garble π G) z =
      ∑ y, (mass μ π y * G.law y z / mass μ (garble π G) z) • post μ π y := by
  funext θ
  rw [post, ite_eq_left hz, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, garble, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [div_mul_eq_mul_div, mul_right_comm (mass μ π y), bayes hμ, mul_assoc]

theorem convex_implies_refinement_safe {f : (Θ → ℝ) → ℝ}
    (hf : ConvexOn ℝ (Simplex Θ) f) (hμ : μ ∈ Simplex Θ)
    (π : Experiment Θ Y) (G : Experiment Y Z) :
    value f μ (garble π G) ≤ value f μ π := by
  calc
    _ ≤ ∑ z, ∑ y, mass μ π y * G.law y z * f (post μ π y) := by
      refine Finset.sum_le_sum fun z _ => ?_
      have hn (y : Y) : 0 ≤ mass μ π y * G.law y z :=
        mul_nonneg (mass_nonneg hμ π y) ((G.row y).1 z)
      rcases (mass_nonneg hμ (garble π G) z).eq_or_lt with hz | hz
      · have hzero : ∀ y, mass μ π y * G.law y z = 0 := fun y =>
          le_antisymm ((Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ y)).trans
            ((coarse_mass μ π G z).symm.trans hz.symm).le) (hn y)
        simp [← hz, hzero]
      · rw [conditional_average hμ π G z hz]
        have hs : ∑ y, mass μ π y * G.law y z / mass μ (garble π G) z = 1 := by
          rw [← Finset.sum_div, ← coarse_mass, div_self hz.ne']
        refine (mul_le_mul_of_nonneg_left
          (hf.map_sum_le (fun i _ => div_nonneg (hn i) hz.le) hs
            (fun i _ => post_simplex hμ π i)) hz.le).trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hz.ne']
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, ← Finset.mul_sum, (G.row _).2, mul_one, value]

def discard (Y : Type*) : Experiment Y Unit where
  law _ _ := 1
  row _ := ⟨fun _ => zero_le_one, by simp⟩

theorem value_discard (f : (Θ → ℝ) → ℝ) (hμ : μ ∈ Simplex Θ) (π : Experiment Θ Y) :
    value f μ (garble π (discard Y)) = f μ := by
  have he : ∀ i z, (garble π (discard Y)).law i z = 1 := by
    intro i z
    simp [garble, discard, (π.row i).2]
  have hm : ∀ z, mass μ (garble π (discard Y)) z = 1 := by
    intro z
    simp [mass, he, hμ.2]
  have hp : ∀ z, post μ (garble π (discard Y)) z = μ := by
    intro z
    funext i
    simp [post, he, hm]
  simp [value, hm, hp]

def mix (r t : Θ → ℝ) (a : ℝ) := a • r + (1 - a) • t

omit [Fintype Θ] in
theorem mix_apply (r t : Θ → ℝ) (a : ℝ) (i : Θ) :
    mix r t a i = a * r i + (1 - a) * t i := rfl

theorem mix_mem {r t : Θ → ℝ} {a : ℝ} (hr : r ∈ Simplex Θ) (ht : t ∈ Simplex Θ)
    (ha : a ∈ Icc (0 : ℝ) 1) : mix r t a ∈ Simplex Θ :=
  simplex_convex hr ht ha.1 (sub_nonneg.mpr ha.2) (by ring)

def splitProb (r t : Θ → ℝ) (a : ℝ) (i : Θ) :=
  if 0 < mix r t a i then a * r i / mix r t a i else 0

variable {r t : Θ → ℝ} {a : ℝ}

theorem split_null_state (hr : r ∈ Simplex Θ) (ht : t ∈ Simplex Θ) (ha : a ∈ Ioo (0 : ℝ) 1)
    (i : Θ) (hz : mix r t a i = 0) : r i = 0 ∧ t i = 0 := by
  rw [mix_apply] at hz
  have hh := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.1.le (hr.1 i))
    (mul_nonneg (sub_nonneg.mpr ha.2.le) (ht.1 i))).mp hz
  exact ⟨(mul_eq_zero.mp hh.1).resolve_left ha.1.ne',
    (mul_eq_zero.mp hh.2).resolve_left (sub_pos.mpr ha.2).ne'⟩

theorem split_bounds (hr : r ∈ Simplex Θ) (ht : t ∈ Simplex Θ) (ha : a ∈ Ioo (0 : ℝ) 1)
    (i : Θ) : splitProb r t a i ∈ Icc (0 : ℝ) 1 := by
  unfold splitProb
  split_ifs with h
  · exact ⟨div_nonneg (mul_nonneg ha.1.le (hr.1 i)) h.le, (div_le_one h).mpr
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha.2.le) (ht.1 i)))⟩
  · exact ⟨le_rfl, zero_le_one⟩

def splitSignal (hr : r ∈ Simplex Θ) (ht : t ∈ Simplex Θ) (ha : a ∈ Ioo (0 : ℝ) 1) :
    Experiment Θ Bool where
  law i b := if b then splitProb r t a i else 1 - splitProb r t a i
  row i := by
    have h := split_bounds hr ht ha i
    constructor
    · intro b
      cases b
      · exact sub_nonneg.mpr h.2
      · exact h.1
    · simp

theorem split_joint (hr : r ∈ Simplex Θ) (ht : t ∈ Simplex Θ) (ha : a ∈ Ioo (0 : ℝ) 1)
    (i : Θ) (b : Bool) :
    mix r t a i * (splitSignal hr ht ha).law i b =
      (if b then a else 1 - a) * (if b then r else t) i := by
  have h : mix r t a i * splitProb r t a i = a * r i := by
    unfold splitProb
    split_ifs with h
    · exact mul_div_cancel₀ _ h.ne'
    · rw [mul_zero]
      exact le_antisymm (mul_nonneg ha.1.le (hr.1 i))
        ((le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha.2.le) (ht.1 i))).trans
          (not_lt.mp h))
  cases b
  · change mix r t a i * (1 - splitProb r t a i) = (1 - a) * t i
    rw [mul_sub, h, mul_one, mix_apply]
    ring
  · exact h

theorem split_bayes (hr : r ∈ Simplex Θ) (ht : t ∈ Simplex Θ) (ha : a ∈ Ioo (0 : ℝ) 1)
    (b : Bool) :
    mass (mix r t a) (splitSignal hr ht ha) b = (if b then a else 1 - a) ∧
    post (mix r t a) (splitSignal hr ht ha) b = (if b then r else t) := by
  have hw : 0 < (if b then a else 1 - a) := by
    split
    exacts [ha.1, sub_pos.mpr ha.2]
  have hm : mass (mix r t a) (splitSignal hr ht ha) b = (if b then a else 1 - a) := by
    simp only [mass, split_joint, ← Finset.mul_sum]
    cases b <;> simp [hr.2, ht.2]
  refine ⟨hm, ?_⟩
  funext i
  rw [post, hm, ite_eq_left hw, split_joint, mul_div_cancel_left₀ _ hw.ne']

theorem split_value (f : (Θ → ℝ) → ℝ) (hr : r ∈ Simplex Θ) (ht : t ∈ Simplex Θ)
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    value f (mix r t a) (splitSignal hr ht ha) = a * f r + (1 - a) * f t := by
  simp [value, (split_bayes hr ht ha _).1, (split_bayes hr ht ha _).2]

theorem not_convex_implies_strict_loss {f : (Θ → ℝ) → ℝ} (hf : ¬ ConvexOn ℝ (Simplex Θ) f) :
    ∃ (r t : Θ → ℝ) (a : ℝ) (hr : r ∈ Simplex Θ) (ht : t ∈ Simplex Θ)
      (ha : a ∈ Ioo (0 : ℝ) 1), mix r t a ∈ Simplex Θ ∧
      value f (mix r t a) (splitSignal hr ht ha) < f (mix r t a) := by
  by_contra! h
  apply hf
  refine ⟨simplex_convex, ?_⟩
  intro r hr t ht a b ha hb hab
  rcases ha.eq_or_lt with h0 | ha
  · subst a
    simp_all only [zero_add, zero_smul, one_smul, le_refl]
  rcases hb.eq_or_lt with h0 | hb
  · subst b
    have : a = 1 := by linarith
    simp [this]
  have he : b = 1 - a := by linarith
  subst b
  have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, by linarith⟩
  exact (h r t a hr ht ha' (mix_mem hr ht ⟨ha.le, ha'.2.le⟩)).trans_eq
    (split_value f hr ht ha')

def RefinementSafe (f : (Θ → ℝ) → ℝ) : Prop :=
  ∀ (μ : Θ → ℝ), μ ∈ Simplex Θ → ∀ (Y Z : Type) [Fintype Y] [Fintype Z]
    (π : Experiment Θ Y) (G : Experiment Y Z), value f μ (garble π G) ≤ value f μ π

theorem refinement_safe_iff_convex (f : (Θ → ℝ) → ℝ) :
    RefinementSafe f ↔ ConvexOn ℝ (Simplex Θ) f := by
  constructor
  · intro hs
    by_contra hf
    obtain ⟨r,t,a,hr,ht,ha,hμ,hlt⟩ := not_convex_implies_strict_loss hf
    have h := hs _ hμ Bool Unit (splitSignal hr ht ha) (discard Bool)
    rw [value_discard f hμ] at h
    exact hlt.not_ge h
  · intro hf μ hμ Y Z _ _ π G
    exact convex_implies_refinement_safe hf hμ π G

/-- A fixed Bayes rule for the same objective makes the posterior value convex. -/
theorem aligned_safe {v : A → Θ → ℝ} {a : (Θ → ℝ) → A} (ha : IsManager v a) :
    RefinementSafe (g v a) := by
  rw [refinement_safe_iff_convex]
  refine ⟨simplex_convex, ?_⟩
  intro x hx y hy α β hα hβ _
  unfold g
  rw [avg_mix, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha x hx _) hα)
    (mul_le_mul_of_nonneg_left (ha y hy _) hβ)

end Signals

/-! ## 3.2. The two-action boundary -/

section Boundary
variable {Θ : Type*} [Fintype Θ]

def residual (dv du μ : Θ → ℝ) := if 0 ≤ avg dv μ then avg du μ else 0
def g_two (u₀ dv du μ : Θ → ℝ) := avg u₀ μ + residual dv du μ

theorem convex_residual_iff (u₀ dv du : Θ → ℝ) :
    ConvexOn ℝ (Simplex Θ) (g_two u₀ dv du) ↔ ConvexOn ℝ (Simplex Θ) (residual dv du) := by
  constructor <;> intro h <;> refine ⟨simplex_convex, ?_⟩ <;> intro x hx y hy a b ha hb hab <;>
    have hc := h.2 hx hy ha hb hab <;>
    simp only [g_two, avg_mix, smul_eq_mul] at hc ⊢ <;> linarith

private theorem avg_step (u c d : Θ → ℝ) (t : ℝ) :
    avg u (c + t • d) = avg u c + t * avg u d := by
  simpa using avg_mix u c d 1 t

private theorem avg_diff (u c d : Θ → ℝ) : avg u (c - d) = avg u c - avg u d := by
  simp only [avg, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem avg_scale (u d : Θ → ℝ) (t : ℝ) : avg u (t • d) = t * avg u d := by
  simp only [avg, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem sum_step (c d : Θ → ℝ) (t : ℝ) :
    ∑ i, (c + t • d) i = ∑ i, c i + t * ∑ i, d i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

private theorem positive_step {c : Θ → ℝ} (hc : ∀ i, 0 < c i) (d : Θ → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < (c + t • d) i := by
  rw [Filter.eventually_all]
  intro i
  have h : Continuous (fun t : ℝ => c i + t * d i) := by fun_prop
  exact h.continuousAt.eventually (lt_mem_nhds (by simpa using hc i))

/-- The two fixed endpoints bound the secant slopes. A function which is zero
on the left therefore has value zero at the switch. -/
private theorem secant_at_switch {f : ℝ → ℝ} {D : Set ℝ} (hf : ConvexOn ℝ D f)
    (hD : D ∈ 𝓝 0) (h1 : 1 ∈ D) (hl : ∀ t < 0, f t = 0) :
    f 0 = 0 ∧ 0 ≤ f 1 := by
  have h0 := mem_of_mem_nhds hD
  have he : ∀ᶠ t : ℝ in 𝓝[<] 0, t ∈ D ∧ t < 0 :=
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds hD)).and self_mem_nhdsWithin
  obtain ⟨u, hu, hu0⟩ := he.exists
  have hnon : 0 ≤ f 0 := by
    have h := hf.slope_mono_adjacent hu h0 (show u < u / 2 by linarith)
      (show u / 2 < 0 by linarith)
    rw [hl u hu0, hl (u / 2) (by linarith), sub_zero, zero_div, sub_zero] at h
    simpa only [zero_mul] using (le_div_iff₀ (show 0 < 0 - u / 2 by linarith)).mp h
  have hlim : Tendsto (fun t : ℝ => (f 1 - f 0) * (0 - t)) (𝓝[<] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (f 1 - f 0) * (0 - t)) := by fun_prop
    simpa only [sub_self, mul_zero] using (hc.continuousWithinAt
      (x := 0) (s := Iio 0)).tendsto
  have hle : f 0 ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [he] with t ht
    have h := hf.slope_mono_adjacent ht.1 h1 ht.2 zero_lt_one
    rw [hl t ht.2, sub_zero, sub_zero, div_one] at h
    exact (div_le_iff₀ (by linarith [ht.2] : 0 < 0 - t)).mp h
  have hz := le_antisymm hle hnon
  have h := hf.slope_mono_adjacent hu h1 hu0 zero_lt_one
  rw [hl u hu0, hz, sub_zero, zero_div, sub_zero, sub_zero, div_one] at h
  exact ⟨hz, h⟩

variable {dv du c x y : Θ → ℝ}

/-- Restrict to the line through a relative interior tie towards a positive belief. -/
private theorem switch_zero (hf : ConvexOn ℝ (Simplex Θ) (residual dv du))
    (hc : ∀ i, 0 < c i) (hs : ∑ i, c i = 1) (hz : avg dv c = 0)
    (hx : x ∈ Simplex Θ) (hxv : 0 < avg dv x) :
    avg du c = 0 ∧ 0 ≤ avg du x := by
  let d := x - c
  let p := fun t : ℝ => c + t • d
  let D := p ⁻¹' Simplex Θ
  have hstep (t : ℝ) : avg dv (p t) = t * avg dv x := by
    simp [p, d, avg_step, avg_diff, hz]
  have hlin (a b t u : ℝ) (hab : a + b = 1) :
      p (a • t + b • u) = a • p t + b • p u := by
    funext i
    simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -c i * hab
  have hconv : ConvexOn ℝ D (fun t => residual dv du (p t)) := by
    constructor
    · intro t ht u hu a b ha hb hab
      change p _ ∈ Simplex Θ
      rw [hlin a b t u hab]
      exact simplex_convex ht hu ha hb hab
    · intro t ht u hu a b ha hb hab
      dsimp only
      rw [hlin a b t u hab]
      exact hf.2 ht hu ha hb hab
  have hD : D ∈ 𝓝 0 := by
    filter_upwards [positive_step hc d] with t ht
    refine ⟨fun i => (ht i).le, ?_⟩
    change ∑ i, (c + t • d) i = 1
    rw [sum_step, hs]
    simp [d, Finset.sum_sub_distrib, hx.2, hs]
  have hp : p 1 = x := by simp [p, d]
  have h1 : (1 : ℝ) ∈ D := by change p 1 ∈ Simplex Θ; rwa [hp]
  have h := secant_at_switch hconv hD h1 (fun t ht => by
    simp [residual, hstep, not_le.mpr (mul_neg_of_neg_of_pos ht hxv)])
  simpa only [show p 0 = c by simp [p], hp, residual, hz, le_refl, hxv.le,
    ite_true] using h

private theorem interior_tie [Nonempty Θ] (hx : x ∈ Simplex Θ) (hxv : 0 < avg dv x)
    (hy : y ∈ Simplex Θ) (hyv : avg dv y < 0) :
    ∃ c : Θ → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i = 1 ∧ avg dv c = 0 := by
  let u : Θ → ℝ := fun _ => (Fintype.card Θ : ℝ)⁻¹
  have hu : ∀ i, 0 < u i := by intro i; unfold u; positivity
  have hus : u ∈ Simplex Θ :=
    ⟨fun i => (hu i).le, by simp [u, Fintype.card_ne_zero]⟩
  have hcont : Continuous (fun t : ℝ => t * avg dv x + (1 - t) * avg dv u) := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t * avg dv x + (1 - t) * avg dv u :=
    (hcont.continuousWithinAt (x := 1)).eventually (lt_mem_nhds (by simpa using hxv))
  obtain ⟨t, ht, ht0, ht1⟩ := (hev.and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      self_mem_nhdsWithin)).exists
  change t < 1 at ht1
  let b := mix x u t
  have hb := mix_mem hx hus (show t ∈ Icc (0 : ℝ) 1 from ⟨ht0.le, ht1.le⟩)
  have hbp (i : Θ) : 0 < b i := add_pos_of_nonneg_of_pos (mul_nonneg ht0.le (hx.1 i))
    (mul_pos (sub_pos.mpr ht1) (hu i))
  have hbv : 0 < avg dv b := by simpa only [b, mix, avg_mix] using ht
  let a := -avg dv y / (avg dv b - avg dv y)
  have hd : 0 < avg dv b - avg dv y := by linarith
  have ha : 0 < a := div_pos (by linarith) hd
  have ha1 : a < 1 := (div_lt_one hd).mpr (by linarith)
  refine ⟨mix b y a, fun i => add_pos_of_pos_of_nonneg (mul_pos ha (hbp i))
    (mul_nonneg (sub_nonneg.mpr ha1.le) (hy.1 i)), (mix_mem hb hy ⟨ha.le, ha1.le⟩).2, ?_⟩
  rw [mix, avg_mix]
  have he : a * (avg dv b - avg dv y) = -avg dv y := div_mul_cancel₀ _ hd.ne'
  linarith

/-- On directions parallel to the simplex the manager's kernel is contained
in the planner's kernel. Small steps preserve strict positivity. -/
private theorem kernel_inclusion (hf : ConvexOn ℝ (Simplex Θ) (residual dv du))
    (hc : ∀ i, 0 < c i) (hs : ∑ i, c i = 1) (hz : avg dv c = 0)
    (hx : x ∈ Simplex Θ) (hxv : 0 < avg dv x)
    (d : Θ → ℝ) (hd : ∑ i, d i = 0) (hv : avg dv d = 0) : avg du d = 0 := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < (c + t • d) i :=
    eventually_nhdsWithin_of_eventually_nhds (positive_step hc d)
  obtain ⟨t, ht, ht0⟩ := (he.and self_mem_nhdsWithin).exists
  have h := (switch_zero hf ht (by rw [sum_step, hd, hs]; ring)
    (by rw [avg_step, hz, hv]; ring) hx hxv).1
  rw [avg_step, (switch_zero hf hc hs hz hx hxv).1, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (ne_of_gt ht0)

theorem two_action_boundary [Nonempty Θ] (u₀ dv du : Θ → ℝ)
    (hpos : ∃ x ∈ Simplex Θ, 0 < avg dv x) (hneg : ∃ y ∈ Simplex Θ, avg dv y < 0) :
    ConvexOn ℝ (Simplex Θ) (g_two u₀ dv du) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∀ μ ∈ Simplex Θ, avg du μ = lam * avg dv μ := by
  rw [convex_residual_iff]
  constructor
  · intro hf
    obtain ⟨x,hx,hxv⟩ := hpos
    obtain ⟨y,hy,hyv⟩ := hneg
    obtain ⟨c,hc,hs,hz⟩ := interior_tie hx hxv hy hyv
    obtain ⟨hcu,hxu⟩ := switch_zero hf hc hs hz hx hxv
    let d := (avg dv x)⁻¹ • (x - c)
    have hd : ∑ i, d i = 0 := by
      simp only [d, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Pi.sub_apply,
        Finset.sum_sub_distrib, hx.2, hs, sub_self, mul_zero]
    have hdv : avg dv d = 1 := by
      unfold d
      rw [avg_scale, avg_diff, hz, sub_zero, inv_mul_cancel₀ hxv.ne']
    refine ⟨avg du d, ?_, ?_⟩
    · simp only [d, avg_scale, avg_diff, hcu, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr hxv.le) hxu
    · intro μ hμ
      have hk := kernel_inclusion hf hc hs hz hx hxv ((μ - c) - avg dv μ • d)
        (by simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul,
              ← Finset.mul_sum, hd, hμ.2, hs]; ring)
        (by rw [avg_diff, avg_diff, avg_scale, hdv, hz]; ring)
      rw [avg_diff, avg_diff, avg_scale, hcu] at hk
      linarith
  · rintro ⟨lam,hl,he⟩
    have hcv : ConvexOn ℝ (Simplex Θ) (avg dv) :=
      ⟨simplex_convex, fun r _ t _ a b _ _ _ => (avg_mix dv r t a b).le⟩
    have h := ((convexOn_const (0 : ℝ) simplex_convex).sup hcv).smul hl
    apply h.congr
    intro μ hμ
    simp only [Pi.sup_apply, smul_eq_mul, residual, he μ hμ]
    split <;> rename_i ht
    · rw [sup_eq_right.mpr ht]
    · rw [sup_eq_left.mpr (le_of_not_ge ht), mul_zero]

/-- Action one wins exactly on the closed positive half-space. -/
def chooseTwo (v : Bool → Θ → ℝ) (μ : Θ → ℝ) : Bool :=
  decide (0 ≤ avg (v true - v false) μ)

theorem chooseTwo_optimal (v : Bool → Θ → ℝ) : IsManager v (chooseTwo v) := by
  intro μ _ b
  unfold chooseTwo
  by_cases h : 0 ≤ avg (v true - v false) μ
  · rw [decide_eq_true h]
    rw [show avg (v true - v false) μ = avg (v true) μ - avg (v false) μ by
      simp [avg, mul_sub, Finset.sum_sub_distrib]] at h
    cases b
    · exact sub_nonneg.mp h
    · exact le_rfl
  · rw [decide_eq_false h]
    rw [show avg (v true - v false) μ = avg (v true) μ - avg (v false) μ by
      simp [avg, mul_sub, Finset.sum_sub_distrib]] at h
    cases b
    · exact le_rfl
    · exact (sub_neg.mp (not_le.mp h)).le

theorem planner_two (u v : Bool → Θ → ℝ) :
    g u (chooseTwo v) = g_two (u false) (v true - v false) (u true - u false) := by
  funext μ
  have he : avg (u true - u false) μ = avg (u true) μ - avg (u false) μ := by
    simp [avg, mul_sub, Finset.sum_sub_distrib]
  by_cases h : 0 ≤ avg (v true - v false) μ <;> simp [g, chooseTwo, g_two, residual, h, he]

theorem two_action_safety [Nonempty Θ] (u v : Bool → Θ → ℝ)
    (hpos : ∃ x ∈ Simplex Θ, 0 < avg (v true - v false) x)
    (hneg : ∃ y ∈ Simplex Θ, avg (v true - v false) y < 0) :
    RefinementSafe (g u (chooseTwo v)) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∀ μ ∈ Simplex Θ,
        avg (u true - u false) μ = lam * avg (v true - v false) μ := by
  rw [refinement_safe_iff_convex, planner_two, two_action_boundary _ _ _ hpos hneg]

end Boundary

/-! ### Binary specialization of the experiment and boundary theorems -/

def fair : Bool → ℝ := fun _ => 1 / 2

theorem fair_mem : fair ∈ Simplex Bool :=
  ⟨fun _ => by norm_num [fair], by norm_num [fair]⟩

def report {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : Experiment Bool Bool where
  law θ y := if θ = y then p else 1 - p
  row θ := by
    constructor
    · intro y
      dsimp only
      split
      · exact hp.1
      · exact sub_nonneg.mpr hp.2
    · cases θ <;> simp

def score (a θ : Bool) : ℝ := if a = θ then 1 else 0
def reward (l h : ℝ) (a θ : Bool) : ℝ := if a = θ then l else h

theorem binary_bayes {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (y : Bool) :
    mass fair (report hp) y = 1 / 2 ∧ post fair (report hp) y y = p ∧
    post fair (report hp) y (!y) = 1 - p := by
  have hm : mass fair (report hp) y = 1 / 2 := by
    cases y <;> simp [mass, fair, report] <;> ring
  refine ⟨hm, ?_⟩
  simp only [post, hm, ite_eq_left (by norm_num : (0 : ℝ) < 1 / 2)]
  cases y <;> simp [fair, report] <;> constructor <;> ring

theorem optimal_manager {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hhalf : 1 / 2 ≤ p)
    {l h : ℝ} (hl : l < h) (y : Bool) :
    let μ := post fair (report hp) y
    (∀ b, avg (score b) μ ≤ avg (score y) μ) ∧ avg (score y) μ = p ∧
    avg (reward l h y) μ = terminal l h p ∧
    (∀ b, avg (reward l h b) μ ≤ avg (reward l h (!y)) μ) ∧
    avg (reward l h (!y)) μ = terminal h l p := by
  obtain ⟨_,hy,hn⟩ := binary_bayes hp y
  have he : terminal l h p ≤ terminal h l p := by
    unfold terminal
    nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) (sub_nonneg.mpr hl.le)]
  cases y <;> simp only [Bool.not_true, Bool.not_false] at hn <;>
    simp [avg, score, reward, hy, hn, Bool.forall_bool, terminal] <;>
    unfold terminal at he <;> repeat' apply And.intro
  all_goals linarith

theorem binary_expectations {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hhalf : 1 / 2 ≤ p) {l h : ℝ} (hl : l < h) :
    (∑ y, mass fair (report hp) y * avg (score y) (post fair (report hp) y)) = p ∧
    (∑ y, mass fair (report hp) y * avg (reward l h y) (post fair (report hp) y)) =
      terminal l h p ∧
    (∑ y, mass fair (report hp) y * avg (reward l h (!y)) (post fair (report hp) y)) =
      terminal h l p := by
  simp only [(optimal_manager hp hhalf hl _).2.1, (optimal_manager hp hhalf hl _).2.2.1,
    (optimal_manager hp hhalf hl _).2.2.2.2, (binary_bayes hp _).1, Fintype.sum_bool]
  exact ⟨by ring, by ring, by ring⟩

theorem strict_blackwell {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hhalf : 1 / 2 ≤ p) (hpq : p < q) :
    (∃ G : Experiment Bool Bool, (garble (report hq) G).law = (report hp).law) ∧
    ¬ ∃ G : Experiment Bool Bool, (garble (report hp) G).law = (report hq).law := by
  obtain ⟨⟨a,ha,he⟩,hr⟩ := strict_report_comparison hhalf hpq hq.2
  constructor
  · refine ⟨report (show 1 - a ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [ha.2], by linarith [ha.1]⟩), ?_⟩
    funext θ y
    cases θ <;> cases y <;> simp [garble, report] <;> linarith
  · rintro ⟨G,hG⟩
    have hm (b : Bool) : G.law b true ∈ Icc (0 : ℝ) 1 :=
      ⟨(G.row b).1 _, (Finset.single_le_sum (f := G.law b)
        (fun i _ => (G.row b).1 i) (Finset.mem_univ true)).trans_eq (G.row b).2⟩
    have h := hr _ (hm true) _ (hm false)
    have h₁ := congrFun (congrFun hG true) true
    have h₂ := congrFun (congrFun hG false) true
    simp [garble, report] at h₁ h₂
    unfold agreement at h
    linarith

theorem binary_boundary {l h : ℝ} (hl : l < h) :
    let dv := score true - score false
    let du := reward l h true - reward l h false
    (l - h < 0 ∧ ∀ μ, avg du μ = (l - h) * avg dv μ) ∧
    (∀ b, avg (reward l h b) fair = (h + l) / 2) ∧
    ¬ ConvexOn ℝ (Simplex Bool) (g_two (reward l h false) dv du) := by
  let δ (b : Bool) := score b
  have hm (b : Bool) : δ b ∈ Simplex Bool := by
    constructor
    · intro i; cases b <;> cases i <;> simp [δ, score]
    · cases b <;> simp [δ, score]
  have hpos : avg (score true - score false) (δ true) = 1 := by simp [avg, δ, score]
  have hneg : avg (score true - score false) (δ false) < 0 := by simp [avg, δ, score]
  have he (μ : Bool → ℝ) : avg (reward l h true - reward l h false) μ =
      (l - h) * avg (score true - score false) μ := by simp [avg, reward, score]; ring
  refine ⟨⟨sub_neg.mpr hl,he⟩, fun b => ?_, fun hc => ?_⟩
  · cases b <;> simp [avg, fair, reward] <;> ring
  · obtain ⟨lam,hlam,hmul⟩ := (two_action_boundary _ _ _
      ⟨_,hm true,hpos.symm ▸ zero_lt_one⟩ ⟨_,hm false,hneg⟩).mp hc
    have hh := hmul _ (hm true)
    rw [he, hpos] at hh
    linarith

theorem binary_tie {l h : ℝ} (b : Bool → Bool) :
    let hp : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
    (∑ y, mass fair (report hp) y * avg (reward l h (b y)) (post fair (report hp) y)) =
      (h + l) / 2 := by
  intro hp
  have he (y : Bool) : post fair (report hp) y = fair := by
    funext θ
    rw [post, (binary_bayes hp y).1]
    cases θ <;> cases y <;> norm_num [fair, report]
  have hv (y : Bool) : avg (reward l h (b y)) fair = (h + l) / 2 := by
    cases b y <;> simp [avg, fair, reward] <;> ring
  simp only [he, hv, (binary_bayes hp _).1, Fintype.sum_bool]
  ring

/-! ## 4. Gaussian choice probabilities -/

open ProbabilityTheory
open scoped NNReal

def φ (x : ℝ) := (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2)
def Φ (x : ℝ) := ∫ t in Iic x, φ t
def Q (x : ℝ) := 1 - Φ x

theorem φ_eq_pdf : φ = gaussianPDFReal 0 1 := by
  funext x
  simp [φ, gaussianPDFReal, one_div]

theorem φ_pos (x : ℝ) : 0 < φ x := by unfold φ; positivity

theorem φ_integrable : Integrable φ := φ_eq_pdf.symm ▸ integrable_gaussianPDFReal 0 1

theorem φ_integral : ∫ t, φ t = 1 := by
  rw [φ_eq_pdf, integral_gaussianPDFReal_eq_one 0 one_ne_zero]

theorem hasDerivAt_φ (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  unfold φ
  convert (((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).const_mul
    (1 / Real.sqrt (2 * Real.pi))) using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

@[fun_prop] theorem continuous_φ : Continuous φ :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_φ x).continuousAt

theorem hasDerivAt_Φ (x : ℝ) : HasDerivAt Φ (φ x) x := by
  have he : Φ = fun u => Φ 0 + ∫ t in (0 : ℝ)..u, φ t := by
    funext u
    rw [← intervalIntegral.integral_Iic_sub_Iic φ_integrable.integrableOn
      φ_integrable.integrableOn]
    unfold Φ
    ring
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (continuous_φ.intervalIntegrable 0 x)
    continuous_φ.stronglyMeasurable.stronglyMeasurableAtFilter continuous_φ.continuousAt).const_add _

@[fun_prop] theorem continuous_Φ : Continuous Φ :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Φ x).continuousAt

theorem hasDerivAt_Q (x : ℝ) : HasDerivAt Q (-φ x) x := (hasDerivAt_Φ x).const_sub 1

@[fun_prop] theorem continuous_Q : Continuous Q := continuous_const.sub continuous_Φ

theorem Q_integral (x : ℝ) : Q x = ∫ t in Ioi x, φ t := by
  have he := intervalIntegral.integral_Iic_add_Ioi (b := x)
    φ_integrable.integrableOn φ_integrable.integrableOn
  unfold Q Φ
  rw [φ_integral] at he
  linarith

private theorem positive_integral {E : Set ℝ} {f : ℝ → ℝ} (hE : MeasurableSet E)
    (hp : 0 < volume E) (hi : IntegrableOn f E) (hf : ∀ t ∈ E, 0 < f t) :
    0 < ∫ t in E, f t := by
  rw [integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem hE).mono fun t ht => (hf t ht).le) hi]
  exact lt_of_lt_of_le (by rwa [Measure.restrict_apply_self] : 0 < volume.restrict E E)
    (measure_mono (show E ⊆ Function.support f from fun t ht => (hf t ht).ne'))

theorem Φ_pos (x : ℝ) : 0 < Φ x :=
  positive_integral measurableSet_Iic (by simp [Real.volume_Iic]) φ_integrable.integrableOn
    (fun t _ => φ_pos t)

theorem Q_pos (x : ℝ) : 0 < Q x := by
  rw [Q_integral]
  exact positive_integral measurableSet_Ioi (by simp [Real.volume_Ioi]) φ_integrable.integrableOn
    (fun t _ => φ_pos t)

theorem Φ_lt_one (x : ℝ) : Φ x < 1 := sub_pos.mp (Q_pos x)
theorem Q_lt_one (x : ℝ) : Q x < 1 := sub_lt_self _ (Φ_pos x)

theorem Φ_eq_cdf : Φ = ⇑(cdf (gaussianReal 0 1)) := by
  funext x
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ← φ_eq_pdf]
  exact (ENNReal.toReal_ofReal (Φ_pos x).le).symm

theorem Φ_atTop : Tendsto Φ atTop (𝓝 1) := Φ_eq_cdf.symm ▸ tendsto_cdf_atTop _
theorem Φ_atBot : Tendsto Φ atBot (𝓝 0) := Φ_eq_cdf.symm ▸ tendsto_cdf_atBot _

theorem Q_atTop : Tendsto Q atTop (𝓝 0) := by
  unfold Q
  simpa only [sub_self] using Φ_atTop.const_sub 1

theorem Φ_zero : Φ 0 = 1 / 2 := by
  have he : φ = fun x : ℝ =>
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    funext x
    unfold φ
    ring_nf
  have h := Q_integral 0
  unfold Q at h
  rw [he, integral_const_mul, integral_gaussian_Ioi, show Real.pi / (1 / 2) = 2 * Real.pi by ring] at h
  have hn : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp at h
  linarith

theorem Q_zero : Q 0 = 1 / 2 := by rw [Q, Φ_zero]; norm_num

theorem φ_atTop : Tendsto φ atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
    simp only [neg_div]
    exact tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).atTop_div_const
      (by norm_num : (0 : ℝ) < 2))
  unfold φ
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul
    (1 / Real.sqrt (2 * Real.pi))

theorem Φ_strictMono : StrictMono Φ :=
  strictMono_of_deriv_pos fun x => (hasDerivAt_Φ x).deriv.symm ▸ φ_pos x

theorem Q_strictAnti : StrictAnti Q := fun _ _ h => sub_lt_sub_left (Φ_strictMono h) _

/-! ### Precision and the law of the difference of score errors -/

def s (β : ℝ) := Real.sqrt (((2 : ℝ) ^ (2 * β) - 1) / 2)

theorem s_zero : s 0 = 0 := by simp [s]

private theorem noise_den_pos {β : ℝ} (h : 0 < β) : 0 < (2 : ℝ) ^ (2 * β) - 1 :=
  sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity))

theorem s_pos {β : ℝ} (h : 0 < β) : 0 < s β :=
  Real.sqrt_pos.2 (half_pos (noise_den_pos h))

@[fun_prop] theorem continuous_s : Continuous s := by
  unfold s
  exact (((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp
    (continuous_const.mul continuous_id) |>.sub continuous_const).div_const _).sqrt

theorem s_atZero : Tendsto s (𝓝[>] 0) (𝓝 0) := by
  simpa only [s_zero] using (continuous_s.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

theorem s_atTop : Tendsto s atTop atTop := by
  have h : Tendsto (fun β : ℝ => (2 : ℝ) ^ (2 * β)) atTop atTop := by
    simp only [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)).const_mul_atTop (Real.log_pos (by norm_num)))
  unfold s
  simp only [sub_eq_add_neg]
  exact Real.tendsto_sqrt_atTop.comp ((h.atTop_add tendsto_const_nhds).atTop_div_const
    (by norm_num : (0 : ℝ) < 2))

theorem hasDerivAt_s {β : ℝ} (h : 0 < β) :
    HasDerivAt s ((Real.log 2 * 2 * (2 : ℝ) ^ (2 * β) / 2) / (2 * s β)) β := by
  have hd := (((((hasDerivAt_id' β).const_mul 2).const_rpow
    (by norm_num : (0 : ℝ) < 2)).sub_const 1).div_const 2).sqrt
      (half_pos (noise_den_pos h)).ne'
  unfold s
  simpa only [mul_one] using hd

theorem deriv_s_pos {β : ℝ} (h : 0 < β) : 0 < deriv s β := by
  rw [(hasDerivAt_s h).deriv]
  have := s_pos h
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  positivity

theorem s_strictMonoOn : StrictMonoOn s (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _) continuous_s.continuousOn
    (fun _ h => deriv_s_pos (interior_subset h))

theorem s_bijective : BijOn s (Ioi 0) (Ioi 0) := by
  refine ⟨fun _ h => s_pos h, s_strictMonoOn.injOn, ?_⟩
  intro z hz
  exact intermediate_value_Ioi continuous_s.continuousOn s_atTop (by rwa [s_zero])

def noiseVar (β : ℝ) : ℝ≥0 := (1 / ((2 : ℝ) ^ (2 * β) - 1)).toNNReal

theorem noiseVar_eq {β : ℝ} (h : 0 < β) :
    (noiseVar β : ℝ) = 1 / ((2 : ℝ) ^ (2 * β) - 1) :=
  Real.coe_toNNReal _ (one_div_nonneg.mpr (noise_den_pos h).le)

section Noise
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {β : ℝ}

theorem error_difference (hx : HasLaw X (gaussianReal 0 (noiseVar β)) P)
    (hy : HasLaw Y (gaussianReal 0 (noiseVar β)) P) (hi : IndepFun X Y P) :
    HasLaw (X - Y) (gaussianReal 0 (noiseVar β + noiseVar β)) P := by
  have hh := hi.neg_right.hasLaw_add hx (gaussianReal_neg hy)
  simpa only [sub_eq_add_neg, gaussianReal_conv_gaussianReal, neg_zero, add_zero] using hh

theorem noisy_choice {β : ℝ} (hb : 0 < β)
    (hx : HasLaw X (gaussianReal 0 (noiseVar β)) P)
    (hy : HasLaw Y (gaussianReal 0 (noiseVar β)) P) (hi : IndepFun X Y P) (gap : ℝ) :
    P.real {ω | X ω ≤ gap + Y ω} = Φ (s β * gap) := by
  have hv : NNReal.mk (s β ^ 2) (sq_nonneg _) * (noiseVar β + noiseVar β) = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_add, NNReal.coe_one, noiseVar_eq hb]
    rw [s, Real.sq_sqrt (half_pos (noise_den_pos hb)).le]
    generalize he : (2 : ℝ) ^ (2 * β) - 1 = d
    have hd := (he ▸ noise_den_pos hb : 0 < d)
    field_simp
    ring
  have hn := gaussianReal_const_mul (error_difference hx hy hi) (s β)
  rw [hv, mul_zero] at hn
  have he : {ω | X ω ≤ gap + Y ω} = {ω | s β * (X - Y) ω ≤ s β * gap} := by
    ext ω
    simp only [mem_ofPred_eq, mul_le_mul_iff_right₀ (s_pos hb), Pi.sub_apply, sub_le_iff_le_add]
  rw [he, Φ_eq_cdf, cdf_eq_real]
  exact hn.measureReal_eq (p := fun z => z ≤ s β * gap) measurableSet_Iic

end Noise

/-! ### 4.1. Continuation depth -/

def m (m₀ mInf k : ℝ) := mInf - (2 : ℝ) ^ (-k) * (mInf - m₀)
def kStar (m₀ mInf : ℝ) := Real.logb 2 ((mInf - m₀) / mInf)
def W (L H m₀ mInf β k : ℝ) := L + (H - L) * Φ (s β * m m₀ mInf k)

section Depth
variable {L H m₀ mInf β k : ℝ}

theorem m_zero (m₀ mInf : ℝ) : m m₀ mInf 0 = m₀ := by simp [m]

theorem m_halving (m₀ mInf k : ℝ) :
    mInf - m m₀ mInf (k + 1) = (mInf - m m₀ mInf k) / 2 := by
  rw [m, m, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (1 : ℝ), Real.rpow_one]
  ring

theorem hasDerivAt_m (m₀ mInf k : ℝ) : HasDerivAt (m m₀ mInf)
    (Real.log 2 * (2 : ℝ) ^ (-k) * (mInf - m₀)) k := by
  convert ((((hasDerivAt_id' k).neg.const_rpow (by norm_num : (0 : ℝ) < 2)).mul_const
    (mInf - m₀)).const_sub mInf) using 1
  · rfl
  · simp only [Pi.neg_apply]
    ring

theorem deriv_m_pos (h₀ : m₀ < 0) (hInf : 0 < mInf) (k : ℝ) : 0 < deriv (m m₀ mInf) k := by
  rw [(hasDerivAt_m m₀ mInf k).deriv]
  exact mul_pos (mul_pos (Real.log_pos (by norm_num)) (by positivity))
    (sub_pos.mpr (h₀.trans hInf))

theorem m_strictMono (h₀ : m₀ < 0) (hInf : 0 < mInf) : StrictMono (m m₀ mInf) :=
  strictMono_of_deriv_pos (deriv_m_pos h₀ hInf)

theorem m_atTop (m₀ mInf : ℝ) : Tendsto (m m₀ mInf) atTop (𝓝 mInf) := by
  have ht : Tendsto (fun k : ℝ => (2 : ℝ) ^ (-k)) atTop (𝓝 0) := by
    simp only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)))).inv_tendsto_atTop
  unfold m
  simpa only [zero_mul, sub_zero] using (ht.mul_const (mInf - m₀)).const_sub mInf

theorem kStar_unique (h₀ : m₀ < 0) (hInf : 0 < mInf) :
    0 < kStar m₀ mInf ∧ ∀ k, m m₀ mInf k = 0 ↔ k = kStar m₀ mInf := by
  have hr : 1 < (mInf - m₀) / mInf := (one_lt_div hInf).mpr (by linarith)
  have he : m m₀ mInf (kStar m₀ mInf) = 0 := by
    rw [m, kStar, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans hr), inv_div,
      div_mul_cancel₀ _ (sub_pos.mpr (h₀.trans hInf)).ne', sub_self]
  exact ⟨Real.logb_pos (by norm_num) hr, fun k =>
    ⟨fun hk => (m_strictMono h₀ hInf).injective (hk.trans he.symm), fun hk => hk.symm ▸ he⟩⟩

theorem W_beta {β : ℝ} (hb : 0 < β) (L H m₀ mInf k : ℝ) :
    deriv (fun b => W L H m₀ mInf b k) β =
      (H - L) * φ (s β * m m₀ mInf k) * deriv s β * m m₀ mInf k := by
  have hs := (hasDerivAt_s hb).differentiableAt.hasDerivAt
  have hd := (((hasDerivAt_Φ _).comp β (hs.mul_const (m m₀ mInf k))).const_mul
    (H - L)).const_add L
  exact hd.deriv.trans (by ring)

private theorem negative_factor {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 := by
  simpa only [mul_zero] using (mul_lt_mul_iff_right₀ ha : a * b < a * 0 ↔ b < 0)

theorem W_beta_sign (h₀ : m₀ < 0) (hInf : 0 < mInf) (hl : L < H) (hb : 0 < β) (k : ℝ) :
    let d := deriv (fun b => W L H m₀ mInf b k) β
    (0 < d ↔ kStar m₀ mInf < k) ∧ (d < 0 ↔ k < kStar m₀ mInf) ∧ (d = 0 ↔ k = kStar m₀ mInf) := by
  dsimp only
  rw [W_beta hb]
  have hp := mul_pos (mul_pos (sub_pos.mpr hl) (φ_pos (s β * m m₀ mInf k))) (deriv_s_pos hb)
  have hz := ((kStar_unique h₀ hInf).2 (kStar m₀ mInf)).mpr rfl
  have hm := m_strictMono h₀ hInf
  rw [mul_pos_iff_of_pos_left hp, negative_factor hp, mul_eq_zero,
    or_iff_right hp.ne', (kStar_unique h₀ hInf).2 k]
  exact ⟨by rw [← hz, hm.lt_iff_lt], by rw [← hz, hm.lt_iff_lt], Iff.rfl⟩

theorem W_k (L H m₀ mInf β k : ℝ) :
    deriv (W L H m₀ mInf β) k =
      (H - L) * deriv (m m₀ mInf) k * (s β * φ (s β * m m₀ mInf k)) := by
  have hm := (hasDerivAt_m m₀ mInf k).differentiableAt.hasDerivAt
  have hd := (((hasDerivAt_Φ _).comp k (hm.const_mul (s β))).const_mul (H - L)).const_add L
  exact hd.deriv.trans (by ring)

theorem W_mixed (hb : 0 < β) (L H m₀ mInf k : ℝ) :
    let z := s β * m m₀ mInf k
    deriv (fun b => deriv (W L H m₀ mInf b) k) β =
      (H - L) * deriv (m m₀ mInf) k * deriv s β * φ z * (1 - z ^ 2) := by
  simp only [W_k]
  have hs := (hasDerivAt_s hb).differentiableAt.hasDerivAt
  have hd := (hs.mul ((hasDerivAt_φ _).comp β (hs.mul_const (m m₀ mInf k)))).const_mul
    ((H - L) * deriv (m m₀ mInf) k)
  exact hd.deriv.trans (by simp only [Function.comp_apply]; ring)

theorem W_mixed_sign (h₀ : m₀ < 0) (hInf : 0 < mInf) (hl : L < H) (hb : 0 < β) (k : ℝ) :
    let z := s β * m m₀ mInf k
    let d := deriv (fun b => deriv (W L H m₀ mInf b) k) β
    (0 < d ↔ |z| < 1) ∧ (d < 0 ↔ 1 < |z|) ∧ (d = 0 ↔ |z| = 1) := by
  dsimp only
  rw [W_mixed hb]
  have hp := mul_pos (mul_pos (mul_pos (sub_pos.mpr hl) (deriv_m_pos h₀ hInf k))
    (deriv_s_pos hb)) (φ_pos (s β * m m₀ mInf k))
  rw [mul_pos_iff_of_pos_left hp, negative_factor hp, mul_eq_zero, or_iff_right hp.ne',
    ← sq_abs (s β * m m₀ mInf k)]
  have hn := abs_nonneg (s β * m m₀ mInf k)
  constructor
  · constructor <;> intro h <;> nlinarith
  constructor
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith

theorem W_from_scores {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    (hb : 0 < β) (hx : HasLaw X (gaussianReal 0 (noiseVar β)) P)
    (hy : HasLaw Y (gaussianReal 0 (noiseVar β)) P) (hi : IndepFun X Y P)
    (L H m₀ mInf k : ℝ) :
    let p := P.real {ω | X ω ≤ m m₀ mInf k + Y ω}
    H * p + L * (1 - p) = W L H m₀ mInf β k := by
  dsimp only
  rw [noisy_choice hb hx hy hi, W]
  ring

theorem precision_comparison (h₀ : m₀ < 0) (hInf : 0 < mInf) (hl : L < H)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℝ) :
    (kStar m₀ mInf < k → W L H m₀ mInf a k < W L H m₀ mInf b k) ∧
    (k < kStar m₀ mInf → W L H m₀ mInf b k < W L H m₀ mInf a k) ∧
    (k = kStar m₀ mInf → W L H m₀ mInf a k = W L H m₀ mInf b k) := by
  have hm := m_strictMono h₀ hInf
  have hs := s_strictMonoOn ha (ha.trans hab) hab
  have he := ((kStar_unique h₀ hInf).2 (kStar m₀ mInf)).2 rfl
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · exact add_lt_add_right (mul_lt_mul_of_pos_left
      (Φ_strictMono (mul_lt_mul_of_pos_right hs (he ▸ hm hk))) (sub_pos.mpr hl)) _
  · exact add_lt_add_right (mul_lt_mul_of_pos_left
      (Φ_strictMono (mul_lt_mul_of_neg_right hs (he ▸ hm hk))) (sub_pos.mpr hl)) _
  · simp [W, hk, he]

end Depth

/-! ### 4.2. Two decisions with one precision -/

def Loss (x : ℝ) := 2 / 5 * Φ (x / 5) + 9 / 10 * Q (x / 5) * Q (9 * x / 10)
def B (x : ℝ) := 2 / 5 - 9 / 10 * Q (9 * x / 10)
def benefit (x : ℝ) := Q (x / 5) * B x

theorem precision_at_nodes {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Φ (s a / 5) < Φ (s b / 5) ∧ Q (9 * s b / 10) < Q (9 * s a / 10) := by
  have h := s_strictMonoOn ha (ha.trans hab) hab
  exact ⟨Φ_strictMono (by linarith), Q_strictAnti (by linarith)⟩

theorem Loss_eq (x : ℝ) : Loss x = 2 / 5 - Q (x / 5) * B x := by
  unfold Loss B Q
  ring

theorem Loss_zero : Loss 0 = 17 / 40 := by norm_num [Loss, Φ_zero, Q_zero]

theorem B_zero : B 0 = -1 / 20 := by norm_num [B, Q_zero]

private theorem scaled_atTop : Tendsto (fun x : ℝ => 9 * x / 10) atTop atTop :=
  (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 9)).atTop_div_const (by norm_num)

private theorem fifth_atTop : Tendsto (fun x : ℝ => x / 5) atTop atTop :=
  tendsto_id.atTop_div_const (by norm_num)

theorem B_atTop : Tendsto B atTop (𝓝 (2 / 5)) := by
  unfold B
  simpa only [Function.comp_def, mul_zero, sub_zero] using
    ((Q_atTop.comp scaled_atTop).const_mul (9 / 10)).const_sub (2 / 5)

theorem Loss_atTop : Tendsto Loss atTop (𝓝 (2 / 5)) := by
  rw [show Loss = fun x => 2 / 5 - Q (x / 5) * B x from funext Loss_eq]
  simpa only [Function.comp_def, zero_mul, sub_zero] using
    ((Q_atTop.comp fifth_atTop).mul B_atTop).const_sub (2 / 5)

/-- Fresh standardized errors at the two nodes. The joint bad expansion
event requires both the root and the continuation to overshoot. -/
theorem tree_loss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    (hx : HasLaw X (gaussianReal 0 1) P) (hy : HasLaw Y (gaussianReal 0 1) P)
    (hi : IndepFun X Y P) (x : ℝ) :
    (1 - 3 / 5) * P.real (X ⁻¹' Iic (x * (3 / 5 - 2 / 5))) +
      (1 - 1 / 10) * P.real (X ⁻¹' Ioi (x * (3 / 5 - 2 / 5)) ∩
        Y ⁻¹' Ioi (x * (1 - 1 / 10))) = Loss x := by
  have htail (t : ℝ) : (gaussianReal 0 1).real (Ioi t) = Q t := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ← φ_eq_pdf,
      ← Q_integral, ENNReal.toReal_ofReal (Q_pos t).le]
  have hhead (t : ℝ) : P.real (X ⁻¹' Iic t) = Φ t := by
    rw [Φ_eq_cdf, cdf_eq_real]
    exact hx.measureReal_eq (p := fun z => z ≤ t) measurableSet_Iic
  have hinter (a b : ℝ) : P.real (X ⁻¹' Ioi a ∩ Y ⁻¹' Ioi b) = Q a * Q b := by
    rw [measureReal_def, hi.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
      ENNReal.toReal_mul]
    change P.real (X ⁻¹' Ioi a) * P.real (Y ⁻¹' Ioi b) = _
    exact congrArg₂ (· * ·)
      ((hx.measureReal_eq (p := fun z => a < z) measurableSet_Ioi).trans (htail a))
      ((hy.measureReal_eq (p := fun z => b < z) measurableSet_Ioi).trans (htail b))
  rw [hhead, hinter, show x * (3 / 5 - 2 / 5) = x / 5 by ring,
    show x * (1 - 1 / 10) = 9 * x / 10 by ring, Loss]
  ring

private theorem neg_density_deriv (t : ℝ) :
    HasDerivAt (fun x => -φ x) (t * φ t) t := by
  have h := (hasDerivAt_φ t).neg
  rw [neg_mul, neg_neg] at h
  exact h

private theorem neg_density_limit : Tendsto (fun t => -φ t) atTop (𝓝 0) := by
  simpa only [neg_zero] using φ_atTop.neg

theorem tail_moment {x : ℝ} (hx : 0 < x) : (∫ t in Ioi x, t * φ t) = φ x := by
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' (a := x) (g' := fun t => t * φ t)
    (fun t _ => neg_density_deriv t) (fun t ht => (mul_pos (hx.trans ht) (φ_pos t)).le)
    neg_density_limit
  simpa only [zero_sub, neg_neg] using he

theorem mills_ratio {x : ℝ} (hx : 0 < x) : x * Q x < φ x := by
  have h₁ : IntegrableOn (fun t => t * φ t) (Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ => neg_density_deriv t)
      (fun t ht => (mul_pos (hx.trans ht) (φ_pos t)).le) neg_density_limit
  have h₂ : IntegrableOn (fun t => x * φ t) (Ioi x) := φ_integrable.integrableOn.const_mul x
  have h := positive_integral measurableSet_Ioi (by simp [Real.volume_Ioi])
    (h₁.sub h₂) (fun t ht => sub_pos.mpr (mul_lt_mul_of_pos_right ht (φ_pos t)))
  simp only [Pi.sub_apply] at h
  rw [integral_sub h₁ h₂, tail_moment hx, integral_const_mul, ← Q_integral] at h
  exact sub_pos.mp h

def hazard (x : ℝ) := φ x / Q x

theorem hazard_pos (x : ℝ) : 0 < hazard x := div_pos (φ_pos x) (Q_pos x)

theorem hasDerivAt_hazard (x : ℝ) :
    HasDerivAt hazard (hazard x * (hazard x - x)) x := by
  have hq := Q_pos x
  convert (hasDerivAt_φ x).div (hasDerivAt_Q x) hq.ne' using 1
  · rfl
  · unfold hazard
    field_simp
    ring

@[fun_prop] theorem continuous_hazard : Continuous hazard :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_hazard x).continuousAt

theorem hazard_deriv_pos {x : ℝ} (hx : 0 < x) :
    0 < deriv (fun y => φ y / Q y) x := by
  change 0 < deriv hazard x
  rw [(hasDerivAt_hazard x).deriv]
  exact mul_pos (hazard_pos x) (sub_pos.mpr ((lt_div_iff₀ (Q_pos x)).mpr (mills_ratio hx)))

theorem hazard_strictMono : StrictMonoOn hazard (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _) continuous_hazard.continuousOn
    (fun _ h => hazard_deriv_pos (interior_subset h))

theorem hasDerivAt_B (x : ℝ) : HasDerivAt B (81 / 100 * φ (9 * x / 10)) x := by
  unfold B
  have hd := (((hasDerivAt_Q _).comp x (((hasDerivAt_id' x).const_mul 9).div_const 10)).const_mul
    (9 / 10)).const_sub (2 / 5)
  convert hd using 1 <;> first | rfl | ring

@[fun_prop] theorem continuous_B : Continuous B :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_B x).continuousAt

theorem deriv_B_pos (x : ℝ) : 0 < deriv B x := by
  rw [(hasDerivAt_B x).deriv]
  exact mul_pos (by norm_num) (φ_pos _)

theorem B_strictMono : StrictMono B := strictMono_of_deriv_pos deriv_B_pos

theorem B_unique_zero : ∃! x : ℝ, 0 < x ∧ B x = 0 := by
  obtain ⟨b,hb,hpos⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (B_atTop.eventually_const_lt (by norm_num : (0 : ℝ) < 2 / 5))).exists
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo hb.le continuous_B.continuousOn
    (show (0 : ℝ) ∈ Ioo (B 0) (B b) from ⟨by rw [B_zero]; norm_num, hpos⟩)
  exact ⟨x, ⟨hx.1,he⟩, fun y hy => B_strictMono.injective (hy.2.trans he.symm)⟩

theorem φ_strictAnti : StrictAntiOn φ (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) continuous_φ.continuousOn
  intro x hx
  rw [(hasDerivAt_φ x).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (interior_subset hx)) (φ_pos x)

theorem deriv_B_strictAnti : StrictAntiOn (deriv B) (Ioi 0) := by
  intro x hx y hy hxy
  rw [(hasDerivAt_B _).deriv, (hasDerivAt_B _).deriv]
  exact mul_lt_mul_of_pos_left (φ_strictAnti (show 0 < 9 * x / 10 by linarith [show 0 < x from hx])
    (show 0 < 9 * y / 10 by linarith [show 0 < y from hy]) (by linarith)) (by norm_num)

@[fun_prop] theorem continuous_deriv_B : Continuous (deriv B) := by
  rw [show deriv B = fun x => 81 / 100 * φ (9 * x / 10) from funext fun x =>
    (hasDerivAt_B x).deriv]
  fun_prop

def logB' (x : ℝ) := deriv B x / B x
def logSlope (x : ℝ) := logB' x - (1 / 5) * hazard (x / 5)

theorem logB'_atTop : Tendsto logB' atTop (𝓝 0) := by
  have hd : Tendsto (deriv B) atTop (𝓝 0) := by
    rw [show deriv B = fun x => 81 / 100 * φ (9 * x / 10) from funext fun x =>
      (hasDerivAt_B x).deriv]
    simpa only [Function.comp_def, mul_zero] using (φ_atTop.comp scaled_atTop).const_mul (81 / 100)
  unfold logB'
  have hh := hd.div B_atTop (by norm_num)
  rw [zero_div] at hh
  exact hh

section AboveCrossing
variable {x₀ x : ℝ}

theorem B_pos_above (he : B x₀ = 0) (hx : x₀ < x) : 0 < B x :=
  he ▸ B_strictMono hx

theorem logB'_atZero (he : B x₀ = 0) : Tendsto logB' (𝓝[>] x₀) atTop := by
  have hlim : Tendsto B (𝓝[>] x₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← he]
      exact continuous_B.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact B_pos_above he hx
  unfold logB'
  simp only [div_eq_mul_inv]
  exact (continuous_deriv_B.continuousWithinAt.tendsto).pos_mul_atTop (deriv_B_pos x₀)
    (tendsto_inv_nhdsGT_zero.comp hlim)

theorem logB'_strictAnti (h₀ : 0 < x₀) (he : B x₀ = 0) :
    StrictAntiOn logB' (Ioi x₀) := by
  intro x hx y hy hxy
  have hxp := B_pos_above he hx
  have hyp := B_pos_above he hy
  exact (div_lt_div_of_pos_right (deriv_B_strictAnti (h₀.trans hx) (h₀.trans hy) hxy)
    hyp).trans (div_lt_div_of_pos_left (deriv_B_pos x) hxp (B_strictMono hxy))

theorem logSlope_strictAnti (h₀ : 0 < x₀) (he : B x₀ = 0) :
    StrictAntiOn logSlope (Ioi x₀) := by
  intro x hx y hy hxy
  have hx' := h₀.trans hx
  have hy' := h₀.trans hy
  have hh := hazard_strictMono (show 0 < x / 5 by positivity)
    (show 0 < y / 5 by positivity) (by linarith)
  unfold logSlope
  linarith [logB'_strictAnti h₀ he hx hy hxy]

theorem benefit_pos (he : B x₀ = 0) (hx : x₀ < x) : 0 < benefit x :=
  mul_pos (Q_pos _) (B_pos_above he hx)

theorem benefit_nonpos (he : B x₀ = 0) (hx : x ≤ x₀) : benefit x ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Q_pos _).le ((B_strictMono.monotone hx).trans_eq he)

theorem benefit_deriv (he : B x₀ = 0) (hx : x₀ < x) :
    HasDerivAt benefit (benefit x * logSlope x) x := by
  have hd := ((hasDerivAt_Q _).comp x ((hasDerivAt_id' x).div_const 5)).mul
    (hasDerivAt_B x).differentiableAt.hasDerivAt
  have hq := Q_pos (x / 5)
  have hb := B_pos_above he hx
  unfold benefit
  convert hd using 1
  · rfl
  · simp only [logSlope, logB', hazard, Function.comp_apply]
    field_simp
    ring

theorem log_derivative (he : B x₀ = 0) (hx : x₀ < x) :
    HasDerivAt (fun t => Real.log (Q (t / 5) * B t))
      (deriv B x / B x - (1 / 5) * (φ (x / 5) / Q (x / 5))) x := by
  have hd := (benefit_deriv he hx).log (benefit_pos he hx).ne'
  rw [mul_div_cancel_left₀ _ (benefit_pos he hx).ne'] at hd
  exact hd

theorem logSlope_zero (h₀ : 0 < x₀) (he : B x₀ = 0) :
    ∃! t : ℝ, x₀ < t ∧ logSlope t = 0 := by
  have hc : Continuous (fun x : ℝ => (1 / 5) * hazard (x / 5)) := by fun_prop
  have hlim : Tendsto logSlope (𝓝[>] x₀) atTop := by
    unfold logSlope
    simp only [sub_eq_add_neg]
    exact (logB'_atZero he).atTop_add hc.continuousWithinAt.tendsto.neg
  obtain ⟨a,ha,ha'⟩ := ((hlim.eventually (eventually_gt_atTop 0)).and
    self_mem_nhdsWithin).exists
  have ha₀ := h₀.trans ha'
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop a).and
    (logB'_atTop.eventually_lt_const (mul_pos (by norm_num : (0 : ℝ) < 1 / 5)
      (hazard_pos (a / 5))))).exists
  have hb₀ := ha₀.trans hb
  have hbneg : logSlope b < 0 := by
    have hh := hazard_strictMono (show 0 < a / 5 by positivity)
      (show 0 < b / 5 by positivity) (by linarith)
    unfold logSlope
    linarith
  have hd : ContinuousOn logSlope (Icc a b) := by
    refine ContinuousOn.sub (continuous_deriv_B.continuousOn.div continuous_B.continuousOn ?_)
      hc.continuousOn
    exact fun t ht => (B_pos_above he (lt_of_lt_of_le ha' ht.1)).ne'
  obtain ⟨t,ht,het⟩ := intermediate_value_Ioo' hb.le hd
    (show (0 : ℝ) ∈ Ioo (logSlope b) (logSlope a) from ⟨hbneg,ha⟩)
  have ht₀ : x₀ < t := lt_trans ha' ht.1
  exact ⟨t, ⟨ht₀,het⟩, fun y hy =>
    (logSlope_strictAnti h₀ he).injOn hy.1 ht₀ (hy.2.trans het.symm)⟩

@[fun_prop] theorem continuous_benefit : Continuous benefit := by unfold benefit; fun_prop

theorem strict_optimum (h₀ : 0 < x₀) (he : B x₀ = 0) {t : ℝ}
    (ht : x₀ < t) (hz : logSlope t = 0) :
    Loss t < 2 / 5 ∧ ∀ x, x ≠ t → Loss t < Loss x := by
  have hanti := logSlope_strictAnti h₀ he
  have hup : StrictMonoOn benefit (Icc x₀ t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_benefit.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(benefit_deriv he hx.1).deriv]
    exact mul_pos (benefit_pos he hx.1) (hz ▸ hanti hx.1 ht hx.2)
  have hdown : StrictAntiOn benefit (Ici t) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) continuous_benefit.continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx₀ := ht.trans hx
    rw [(benefit_deriv he hx₀).deriv]
    exact mul_neg_of_pos_of_neg (benefit_pos he hx₀) (hz ▸ hanti ht hx₀ hx)
  have hp := benefit_pos he ht
  rw [Loss_eq]
  refine ⟨sub_lt_self _ hp, ?_⟩
  intro x hne
  rw [Loss_eq]
  apply sub_lt_sub_left
  rcases lt_or_gt_of_ne hne with hx | hx
  · rcases le_total x x₀ with hx₀ | hx₀
    · exact lt_of_le_of_lt (benefit_nonpos he hx₀) hp
    · exact hup ⟨hx₀,hx.le⟩ ⟨ht.le,le_rfl⟩ hx
  · exact hdown (show t ∈ Ici t from le_refl t) (show x ∈ Ici t from hx.le) hx

end AboveCrossing

theorem unique_minimizing_precision_strict :
    ∃ t : ℝ, 0 < t ∧ (∀ x ≥ 0, x ≠ t → Loss t < Loss x) ∧
      Loss t < 2 / 5 ∧ (2 / 5 : ℝ) < 17 / 40 := by
  obtain ⟨x₀,⟨h₀,he⟩,_⟩ := B_unique_zero
  obtain ⟨t,⟨ht,hz⟩,_⟩ := logSlope_zero h₀ he
  obtain ⟨hlt,hs⟩ := strict_optimum h₀ he ht hz
  exact ⟨t, h₀.trans ht, fun x _ => hs x, hlt, by norm_num⟩

theorem unique_minimizing_precision :
    ∃! t : ℝ, 0 < t ∧ ∀ x ≥ 0, Loss t ≤ Loss x := by
  obtain ⟨t,ht,hs,_⟩ := unique_minimizing_precision_strict
  refine ⟨t, ⟨ht, fun x hx => ?_⟩, fun x hx => ?_⟩
  · rcases eq_or_ne x t with rfl | hn
    · exact le_rfl
    · exact (hs x hx hn).le
  · exact Classical.byContradiction fun hn => (hs x hx.1.le hn).not_ge (hx.2 t ht.le)

theorem unique_minimizing_beta_strict :
    ∃ β : ℝ, 0 < β ∧ (∀ b ≥ 0, b ≠ β → Loss (s β) < Loss (s b)) ∧
      Loss (s β) < 2 / 5 ∧ (2 / 5 : ℝ) < Loss (s 0) := by
  obtain ⟨t,ht,hs,hlt,hlim⟩ := unique_minimizing_precision_strict
  obtain ⟨β,hβ,he⟩ := s_bijective.surjOn (show t ∈ Ioi 0 from ht)
  rw [s_zero, Loss_zero]
  refine ⟨β, hβ, ?_, he.symm ▸ hlt, hlim⟩
  intro b hb hn
  rw [he]
  refine hs _ (Real.sqrt_nonneg _) ?_
  intro heq
  rcases hb.eq_or_lt with h | h
  · rw [← h, s_zero] at heq
    exact ht.ne heq
  · exact hn (s_bijective.injOn h hβ (heq.trans he.symm))

theorem unique_minimizing_beta :
    ∃! β : ℝ, 0 < β ∧ ∀ b ≥ 0, Loss (s β) ≤ Loss (s b) := by
  obtain ⟨β,hβ,hs,_⟩ := unique_minimizing_beta_strict
  refine ⟨β, ⟨hβ, fun b hb => ?_⟩, fun b hb => ?_⟩
  · rcases eq_or_ne b β with rfl | hn
    · exact le_rfl
    · exact (hs b hb hn).le
  · exact Classical.byContradiction fun hn => (hs b hb.1.le hn).not_ge (hb.2 β hβ.le)

theorem Loss_s_atZero : Tendsto (fun b => Loss (s b)) (𝓝[>] 0) (𝓝 (17 / 40)) := by
  have hc : Continuous Loss := by unfold Loss; fun_prop
  rw [← Loss_zero]
  exact (hc.tendsto _).comp s_atZero

theorem Loss_s_atTop : Tendsto (fun b => Loss (s b)) atTop (𝓝 (2 / 5)) :=
  Loss_atTop.comp s_atTop

/-! ## Combined export

The fields keep the quantifiers and hypotheses local to each comparison.
In particular, refinement safety is tested at *all* priors, and the depth
and noise assumptions are absent from the finite experiment results.
-/

universe u

structure PaperResults : Prop where
  flip : ∀ {p q : ℝ}, 1 / 2 ≤ p → p < q → q ≤ 1 →
    let a := (q - p) / (2 * q - 1)
    (0 ≤ a ∧ a ≤ 1 / 2) ∧ q * (1 - a) + (1 - q) * a = p
  ceiling : ∀ {p x y : ℝ}, 1 / 2 ≤ p → x ≤ 1 → 0 ≤ y →
    agreement p x y = 1 / 2 + (p - 1 / 2) * (x - y) ∧ agreement p x y ≤ p
  reports : ∀ {p q : ℝ}, 1 / 2 ≤ p → p < q → q ≤ 1 →
    (∃ a ∈ Icc (0 : ℝ) (1 / 2), q * (1 - a) + (1 - q) * a = p) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, agreement p x y < q
  payoffs : ∀ {p q l h : ℝ}, p < q → l < h →
    (agreement q 1 0 - agreement p 1 0 = q - p ∧ 0 < q - p) ∧
    terminal l h p - terminal l h q = (q - p) * (h - l) ∧
    terminal h l q - terminal h l p = (q - p) * (h - l) ∧
    0 < (q - p) * (h - l)
  refinement : ∀ {Θ : Type u} [Fintype Θ] (f : (Θ → ℝ) → ℝ),
    RefinementSafe f ↔ ConvexOn ℝ (Simplex Θ) f
  boundary : ∀ {Θ : Type u} [Fintype Θ] [Nonempty Θ] (u₀ dv du : Θ → ℝ),
    (∃ x ∈ Simplex Θ, 0 < avg dv x) → (∃ y ∈ Simplex Θ, avg dv y < 0) →
    (ConvexOn ℝ (Simplex Θ) (g_two u₀ dv du) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∀ μ ∈ Simplex Θ, avg du μ = lam * avg dv μ)
  threshold : ∀ {m₀ mInf : ℝ}, m₀ < 0 → 0 < mInf →
    0 < kStar m₀ mInf ∧ ∀ k, m m₀ mInf k = 0 ↔ k = kStar m₀ mInf
  precisionEffect : ∀ {L H m₀ mInf β : ℝ}, m₀ < 0 → 0 < mInf → L < H → 0 < β → ∀ k,
    let d := deriv (fun b => W L H m₀ mInf b k) β
    (0 < d ↔ kStar m₀ mInf < k) ∧ (d < 0 ↔ k < kStar m₀ mInf) ∧ (d = 0 ↔ k = kStar m₀ mInf)
  mixed : ∀ {β : ℝ}, 0 < β → ∀ L H m₀ mInf k,
    let z := s β * m m₀ mInf k
    deriv (fun b => deriv (W L H m₀ mInf b) k) β =
      (H - L) * deriv (m m₀ mInf) k * deriv s β * φ z * (1 - z ^ 2)
  mixedSign : ∀ {L H m₀ mInf β : ℝ}, m₀ < 0 → 0 < mInf → L < H → 0 < β → ∀ k,
    let z := s β * m m₀ mInf k
    let d := deriv (fun b => deriv (W L H m₀ mInf b) k) β
    (0 < d ↔ |z| < 1) ∧ (d < 0 ↔ 1 < |z|) ∧ (d = 0 ↔ |z| = 1)
  mills : ∀ {x : ℝ}, 0 < x → x * Q x < φ x
  endpoints : Loss 0 = 17 / 40 ∧ Tendsto Loss atTop (𝓝 (2 / 5))
  optimum : ∃! t : ℝ, 0 < t ∧ ∀ x ≥ 0, Loss t ≤ Loss x
  optimumStrict : ∃ t : ℝ, 0 < t ∧ (∀ x ≥ 0, x ≠ t → Loss t < Loss x) ∧
    Loss t < 2 / 5 ∧ (2 / 5 : ℝ) < 17 / 40
  optimumBeta : ∃! β : ℝ, 0 < β ∧ ∀ b ≥ 0, Loss (s β) ≤ Loss (s b)
  optimumBetaStrict : ∃ β : ℝ, 0 < β ∧ (∀ b ≥ 0, b ≠ β → Loss (s β) < Loss (s b)) ∧
    Loss (s β) < 2 / 5 ∧ (2 / 5 : ℝ) < Loss (s 0)

theorem bw_main : PaperResults.{u} where
  flip := forward_flip
  ceiling := reverse_ceiling
  reports := strict_report_comparison
  payoffs := reversal
  refinement := refinement_safe_iff_convex
  boundary := two_action_boundary
  threshold := kStar_unique
  precisionEffect := W_beta_sign
  mixed := W_mixed
  mixedSign := W_mixed_sign
  mills := mills_ratio
  endpoints := ⟨Loss_zero, Loss_atTop⟩
  optimum := unique_minimizing_precision
  optimumStrict := unique_minimizing_precision_strict
  optimumBeta := unique_minimizing_beta
  optimumBetaStrict := unique_minimizing_beta_strict

end Proofs.Blackwell.BW_A1
