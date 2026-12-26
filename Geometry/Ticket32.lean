module

public import Geometry.Ticket15
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Geometry.Ticket31
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

/-!
# Билет 32. Выделение первой оси

Сборник, с. 65–66 (PDF 66–67). Берём максимум на сфере, дополняем
максимизатор до ортонормированного базиса по билету 15. Один аргумент
с производной применяем дважды, к окружностям в плоскостях 12 и 13.
-/

@[expose] public section

noncomputable section

open Matrix Module Real
open scoped RealInnerProductSpace

namespace Geometry.Ticket32

abbrev E := EuclideanSpace ℝ (Fin 3)

variable (Q : Matrix (Fin 3) (Fin 3) ℝ)

def B (u v : E) : ℝ := u.ofLp ⬝ᵥ Q *ᵥ v.ofLp

def q (u : E) : ℝ := Ticket31.quad Q u.ofLp

lemma symm (h : Qᵀ = Q) (u v : E) : B Q u v = B Q v u :=
  Ticket31.symmetry Q h _ _

lemma add_left (u v w : E) : B Q (u + v) w = B Q u w + B Q v w :=
  add_dotProduct u.ofLp v.ofLp _

lemma add_right (u v w : E) : B Q u (v + w) = B Q u v + B Q u w := by
  change u.ofLp ⬝ᵥ Q *ᵥ (v.ofLp + w.ofLp) = _
  rw [mulVec_add, dotProduct_add]
  rfl

lemma scale_left (a : ℝ) (u v : E) : B Q (a • u) v = a * B Q u v :=
  smul_dotProduct a u.ofLp _

lemma scale_right (a : ℝ) (u v : E) : B Q u (a • v) = a * B Q u v := by
  change u.ofLp ⬝ᵥ Q *ᵥ (a • v.ofLp) = _
  rw [mulVec_smul, dotProduct_smul]
  rfl

lemma continuous_q : Continuous (q Q) := by
  unfold q Ticket31.quad
  simp only [mulVec, dotProduct]
  fun_prop

/-- (32.2). По Гейне — Борелю сфера компактна. Знак формы не ограничен. -/
lemma maximum : ∃ u : E, ‖u‖ = 1 ∧ ∀ v : E, ‖v‖ = 1 → q Q v ≤ q Q u := by
  have hc : IsCompact (Metric.sphere (0 : E) 1) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨Metric.isClosed_sphere,
      Metric.isBounded_sphere⟩
  have hn : (Metric.sphere (0 : E) 1).Nonempty := by
    refine ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 _
  obtain ⟨u, hu, hm⟩ := hc.exists_isMaxOn hn (continuous_q Q).continuousOn
  rw [Metric.mem_sphere, dist_zero_right] at hu
  exact ⟨u, hu, fun v hv ↦ hm (by simpa only [Metric.mem_sphere, dist_zero_right] using hv)⟩

lemma extend (u : E) (hu : ‖u‖ = 1) :
    ∃ e : Basis (Fin 3) ℝ E, Orthonormal ℝ e ∧ e 0 = u := by
  have hg : Orthonormal ℝ (fun _ : Fin 1 ↦ u) :=
    ⟨fun _ ↦ hu, fun i j ne ↦ (ne (Subsingleton.elim i j)).elim⟩
  obtain ⟨c, hc, keep⟩ := Ticket15.orthonormal_extension
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis hg
  let f : Fin 3 ≃ (Fin 1 ⊕ₗ Fin (3 - 1)) :=
    (finSumFinEquiv (m := 1) (n := 2)).symm.trans toLex
  refine ⟨c.reindex f.symm, ?_, ?_⟩
  · simpa only [Basis.coe_reindex, Equiv.symm_symm] using hc.comp f f.injective
  · rw [Basis.reindex_apply]
    exact keep 0

/-- Окружность в плоскости двух осей. -/
def circle (u v : E) (t : ℝ) : E := cos t • u + sin t • v

lemma circle_unit {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (t : ℝ) : ‖circle u v t‖ = 1 := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  have hs : ‖circle u v t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [circle, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, huv, hvu]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv]
    nlinarith [sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg (circle u v t)]

def g (a b p t : ℝ) := a * cos t ^ 2 + b * sin t ^ 2 + 2 * p * cos t * sin t

lemma restrict_circle (h : Qᵀ = Q) (u v : E) (t : ℝ) :
    q Q (circle u v t) = g (B Q u u) (B Q v v) (B Q u v) t := by
  change B Q (circle u v t) (circle u v t) = _
  simp only [circle, g, add_left, add_right, scale_left, scale_right, symm Q h v u]
  ring

lemma deriv_g (a b p t : ℝ) :
    HasDerivAt (g a b p)
      (2 * (b - a) * sin t * cos t + 2 * p * (cos t ^ 2 - sin t ^ 2)) t := by
  have hc := hasDerivAt_cos t
  have hs := hasDerivAt_sin t
  have hd := (((hc.pow 2).const_mul a).add ((hs.pow 2).const_mul b)).add
    ((hc.const_mul (2 * p)).mul hs)
  exact hd.congr_deriv (by ring)

/-- Ферма в нуле. Параметр окружности пробегает всю прямую. -/
lemma mixed_zero (h : Qᵀ = Q) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (hm : ∀ w : E, ‖w‖ = 1 → q Q w ≤ q Q u) : B Q u v = 0 := by
  have hmax : IsLocalMax (g (B Q u u) (B Q v v) (B Q u v)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change g _ _ _ t ≤ g _ _ _ 0
    rw [← restrict_circle Q h, ← restrict_circle Q h]
    have h0 : circle u v 0 = u := by simp [circle]
    rw [h0]
    exact hm _ (circle_unit hu hv huv t)
  have hz := hmax.hasDerivAt_eq_zero (deriv_g _ _ _ 0)
  simpa using hz

/-- До выбора осей все три смешанных члена могут быть ненулевыми. -/
lemma expand (h : Qᵀ = Q) (u v w : E) (x y z : ℝ) :
    q Q (x • u + y • v + z • w) =
      B Q u u * x ^ 2 + B Q v v * y ^ 2 + B Q w w * z ^ 2 +
      2 * B Q u v * x * y + 2 * B Q u w * x * z + 2 * B Q v w * y * z := by
  change B Q (x • u + y • v + z • w) (x • u + y • v + z • w) = _
  simp only [add_left, add_right, scale_left, scale_right, symm Q h v u,
    symm Q h w u, symm Q h w v]
  ring

/-- (32.3)–(32.4). Каждая окружность устраняет свой смешанный член. -/
lemma first_axis (h : Qᵀ = Q) :
    ∃ e : Basis (Fin 3) ℝ E, Orthonormal ℝ e ∧
      B Q (e 0) (e 1) = 0 ∧ B Q (e 0) (e 2) = 0 := by
  obtain ⟨u, hu, hm⟩ := maximum Q
  obtain ⟨e, he, h0⟩ := extend u hu
  rw [← h0] at hm
  refine ⟨e, he, ?_, ?_⟩
  · exact mixed_zero Q h (he.1 0) (he.1 1) (he.2 (by decide)) hm
  · exact mixed_zero Q h (he.1 0) (he.1 2) (he.2 (by decide)) hm

/-- Теорема 32.1. Коэффициент при yz пока сохраняется. -/
theorem theorem32_1 (h : Qᵀ = Q) :
    ∃ e : Basis (Fin 3) ℝ E, Orthonormal ℝ e ∧ ∀ x y z : ℝ,
      q Q (x • e 0 + y • e 1 + z • e 2) =
        B Q (e 0) (e 0) * x ^ 2 + B Q (e 1) (e 1) * y ^ 2 +
        B Q (e 2) (e 2) * z ^ 2 + 2 * B Q (e 1) (e 2) * y * z := by
  obtain ⟨e, he, h12, h13⟩ := first_axis Q h
  refine ⟨e, he, fun x y z ↦ ?_⟩
  rw [expand Q h, h12, h13]
  ring

#print axioms maximum
#print axioms mixed_zero
#print axioms theorem32_1

end Geometry.Ticket32
