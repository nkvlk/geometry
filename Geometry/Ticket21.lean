module

public import Geometry.Ticket15
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.FieldSimp
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

/-!
# Билет 21. Существование и единственность векторного произведения (PDF 44–45).
Ориентацию задаёт фиксированный правый ортонормированный базис g.
-/

@[expose] public section
noncomputable section

open Real Module Geometry.Ticket15

namespace Geometry.Ticket21

open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev Frame (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  OrthonormalBasis (Fin 3) ℝ V

variable (g : Frame V) (a b : V)

def vol (z : V) := g.toBasis.det ![a, b, z]

def Dep := a = 0 ∨ ∃ t : ℝ, b = t • a

lemma dep_iff : Dep a b ↔ ¬LinearIndependent ℝ ![b, a] := by
  simp [Dep, linearIndependent_fin2, eq_comm]
  tauto

def area := √(‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2)

def Product (w : V) :=
  (Dep a b ∧ w = 0) ∨ (¬Dep a b ∧ ‖w‖ = area a b ∧
    ⟪w, a⟫ = 0 ∧ ⟪w, b⟫ = 0 ∧ 0 < vol g a b w)

lemma change (f : Frame V) (z : V) :
    vol g a b z = g.toBasis.det f * vol f a b z := by
  simp only [vol, Basis.det_apply, ← Matrix.det_mul]
  exact congrArg Matrix.det (g.toBasis.toMatrix_mul_toMatrix f.toBasis ![a,b,z]).symm

lemma same_orientation (f : Frame V) (pos : 0 < g.toBasis.det f) (z : V) :
    vol g a b z = vol f a b z := by
  have one := (g.det_to_matrix_orthonormalBasis_real f).resolve_right (by linarith)
  rw [change g a b f, one, one_mul]

lemma component (i j : Fin 3) (ne : i ≠ j) : ⟪g i, g j⟫ = 0 :=
  g.orthonormal.2 ne

lemma self (i : Fin 3) : ⟪g i, g i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, g.orthonormal.1, one_pow]

include g in
lemma extend {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x, y⟫ = 0) :
    ∃ f : Frame V, f 0 = x ∧ f 1 = y := by
  have h : Orthonormal ℝ ![x, y] := by
    constructor
    · intro i
      fin_cases i <;> assumption
    · intro i j ne
      fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm y x]
  obtain ⟨c, hc, keep⟩ := orthonormal_extension g.toBasis h
  let e : Fin 3 ≃ (Fin 2 ⊕ₗ Fin (3 - 2)) :=
    (finSumFinEquiv (m := 2) (n := 1)).symm.trans toLex
  have he : Orthonormal ℝ (c.reindex e.symm) := by
    simpa only [Basis.coe_reindex, Equiv.symm_symm] using hc.comp e e.injective
  refine ⟨(c.reindex e.symm).toOrthonormalBasis he, ?_, ?_⟩
  · rw [Basis.coe_toOrthonormalBasis, Basis.reindex_apply]
    exact keep 0
  · rw [Basis.coe_toOrthonormalBasis, Basis.reindex_apply]
    exact keep 1

include g in
/-- Грам — Шмидт. Числа r, s равны длинам a и остатка b′. -/
lemma adapted (h : ¬Dep a b) :
    ∃ (f : Frame V) (r s t : ℝ), 0 < r ∧ 0 < s ∧
      a = r • f 0 ∧ b = t • f 0 + s • f 1 := by
  have ha : a ≠ 0 := fun e ↦ h (.inl e)
  let x := unitVec a
  let t := ⟪b, x⟫
  let u := b - t • x
  have hx : ‖x‖ = 1 := unit_norm ha
  have hu : u ≠ 0 := by
    intro hz
    have e : b = t • x := sub_eq_zero.mp hz
    exact h (.inr ⟨t * ‖a‖⁻¹, by rw [mul_smul]; exact e⟩)
  have ho : ⟪x, unitVec u⟫ = 0 := by
    rw [unitVec, real_inner_smul_right]
    have eq : ⟪x, u⟫ = 0 := by
      rw [show u = b - t • x by rfl, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hx, real_inner_comm b x]
      simp [t]
    rw [eq, mul_zero]
  obtain ⟨f, h0, h1⟩ := extend g hx (unit_norm hu) ho
  refine ⟨f, ‖a‖, ‖u‖, t, norm_pos_iff.mpr ha, norm_pos_iff.mpr hu, ?_, ?_⟩
  · rw [h0, show x = ‖a‖⁻¹ • a by rfl, smul_inv_smul₀ (norm_ne_zero_iff.mpr ha)]
  · rw [h0, h1, unitVec, smul_inv_smul₀ (norm_ne_zero_iff.mpr hu)]
    exact (add_sub_cancel _ _).symm

lemma coordinates (z : V) :
    vol g a b z =
      ⟪g 0, a⟫ * ⟪g 1, b⟫ * ⟪g 2, z⟫ - ⟪g 0, a⟫ * ⟪g 1, z⟫ * ⟪g 2, b⟫ -
      ⟪g 0, b⟫ * ⟪g 1, a⟫ * ⟪g 2, z⟫ + ⟪g 0, b⟫ * ⟪g 1, z⟫ * ⟪g 2, a⟫ +
      ⟪g 0, z⟫ * ⟪g 1, a⟫ * ⟪g 2, b⟫ - ⟪g 0, z⟫ * ⟪g 1, b⟫ * ⟪g 2, a⟫ := by
  simp [vol, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

variable (f : Frame V) (r s t : ℝ)

lemma triangular (z : V) :
    vol g (r • f 0) (t • f 0 + s • f 1) z =
    g.toBasis.det f * (r * s) * ⟪f 2, z⟫ := by
  rw [change g _ _ f, coordinates]
  simp only [inner_add_right, real_inner_smul_right, self, component f 0 1 (by decide),
    component f 1 0 (by decide), component f 2 0 (by decide), component f 2 1 (by decide)]
  ring

lemma area_frame (hr : 0 < r) (hs : 0 < s) :
    area (r • f 0) (t • f 0 + s • f 1) = r * s := by
  unfold area
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    self, component f 0 1 (by decide), component f 1 0 (by decide)]
  convert sqrt_sq (mul_pos hr hs).le using 2
  ring

lemma normal (hr : 0 < r) (hs : 0 < s) (w : V) (ha : ⟪w, r • f 0⟫ = 0)
    (hb : ⟪w, t • f 0 + s • f 1⟫ = 0) : w = ⟪f 2, w⟫ • f 2 := by
  rw [real_inner_smul_right, real_inner_comm] at ha
  have h0 := (mul_eq_zero.mp ha).resolve_left hr.ne'
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (f 0),
    real_inner_comm (f 1), h0, mul_zero, zero_add] at hb
  have h1 := (mul_eq_zero.mp hb).resolve_left hs.ne'
  simpa only [Fin.sum_univ_three, OrthonormalBasis.repr_apply_apply, h0, h1, zero_smul,
    zero_add] using (f.sum_repr w).symm

/-- Множитель σ = ±1 ориентирует последнюю ось. -/
lemma unique_scalar (m l : ℝ) (hm : 0 < m) (hl : |l| = m)
    (hp : 0 < g.toBasis.det f * m * l) : l = g.toBasis.det f * m := by
  rcases g.det_to_matrix_orthonormalBasis_real f with h | h
  · rw [h, one_mul] at hp ⊢
    rwa [abs_of_pos (pos_of_mul_pos_right hp hm.le)] at hl
  rw [h, neg_one_mul] at hp ⊢
  have hn : l < 0 := by
    by_contra! hle
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) hle)
  rw [abs_of_neg hn] at hl
  linarith

lemma frame_product (hr : 0 < r) (hs : 0 < s)
    (hi : ¬Dep (r • f 0) (t • f 0 + s • f 1)) (w : V) :
    Product g (r • f 0) (t • f 0 + s • f 1) w ↔
      w = (g.toBasis.det f * (r * s)) • f 2 := by
  rw [Product, area_frame f r s t hr hs, triangular g f]
  constructor
  · rintro (⟨d, _⟩ | ⟨_, length, ha, hb, pos⟩)
    · exact (hi d).elim
    have e := normal f r s t hr hs w ha hb
    have mag : |⟪f 2, w⟫| = r * s := by
      rw [e, norm_smul, f.orthonormal.1, mul_one, Real.norm_eq_abs] at length
      exact length
    exact e.trans (congrArg (fun l : ℝ ↦ l • f 2) (unique_scalar g f _ _ (mul_pos hr hs) mag pos))
  rintro rfl
  refine .inr ⟨hi, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, f.orthonormal.1, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos hr hs)]
    rcases g.det_to_matrix_orthonormalBasis_real f with e | e <;> simp [e]
  · simp [real_inner_smul_left, real_inner_smul_right, component f 2 0 (by decide)]
  · simp [real_inner_smul_left, inner_add_right, real_inner_smul_right,
      component f 2 0 (by decide), component f 2 1 (by decide)]
  · rw [real_inner_smul_right, self, mul_one, ← sq]
    apply sq_pos_of_ne_zero
    rcases g.det_to_matrix_orthonormalBasis_real f with e | e <;> rw [e] <;> positivity

theorem theorem21_1 : ∃! w : V, Product g a b w := by
  by_cases hd : Dep a b
  · exact ⟨0, .inl ⟨hd, rfl⟩, fun w hw ↦ (hw.resolve_right (fun k ↦ k.1 hd)).2⟩
  obtain ⟨f, r, s, t, hr, hs, rfl, rfl⟩ := adapted g a b hd
  exact ⟨_, (frame_product g f r s t hr hs hd _).mpr rfl,
    fun w hw ↦ (frame_product g f r s t hr hs hd w).mp hw⟩

def cross := (theorem21_1 g a b).choose

lemma spec : Product g a b (cross g a b) := (theorem21_1 g a b).choose_spec.1

/-- (21.5). Явная сумма в произвольной конечной размерности. -/
lemma represent {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) (l : V →ₗ[ℝ] ℝ) :
    ∃! w : V, ∀ z, l z = ⟪w, z⟫ := by
  let w := ∑ i, l (e i) • e i
  have eq (z : V) : l z = ⟪w, z⟫ := by
    calc
      l z = l (∑ i, (e.repr z i) • e i) := by rw [e.sum_repr]
      _ = ⟪w, z⟫ := by
        simp [w, map_sum, sum_inner, real_inner_smul_left,
          OrthonormalBasis.repr_apply_apply, mul_comm]
  refine ⟨w, eq, ?_⟩
  intro u hu
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, ← hu, ← eq, sub_self]

lemma functional : ∃ l : V →ₗ[ℝ] ℝ, ∀ z, l z = vol g a b z := by
  refine ⟨⟨⟨vol g a b, ?_⟩, ?_⟩, fun _ ↦ rfl⟩
  · intro x y
    simp only [coordinates, inner_add_right]
    ring
  · intro c x
    simp only [coordinates, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]
    ring

lemma cross_dot (z : V) : ⟪cross g a b, z⟫ = vol g a b z := by
  by_cases hd : Dep a b
  · have eq := ((spec g a b).resolve_right (fun k ↦ k.1 hd)).2
    rw [eq, inner_zero_left, coordinates]
    rcases hd with rfl | ⟨t, rfl⟩
    · simp
    · simp only [real_inner_smul_right]
      ring
  obtain ⟨f, r, s, t, hr, hs, rfl, rfl⟩ := adapted g a b hd
  rw [(frame_product g _ _ _ _ hr hs hd _).mp (spec _ _ _), triangular, real_inner_smul_left]

lemma by_volume (w : V) : w = cross g a b ↔ ∀ z, ⟪w, z⟫ = vol g a b z := by
  obtain ⟨l, el⟩ := functional g a b
  exact ⟨fun h z ↦ h.symm ▸ cross_dot g a b z, fun h ↦ (represent g l).unique
    (fun z ↦ (el z).trans (h z).symm) (fun z ↦ (el z).trans (cross_dot g a b z).symm)⟩

lemma cross_norm : ‖cross g a b‖ = area a b := by
  rcases spec g a b with ⟨hd, hz⟩ | h
  · rw [hz, norm_zero, area]
    rcases hd with rfl | ⟨t, rfl⟩
    · simp
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      real_inner_self_eq_norm_sq, show ‖a‖ ^ 2 * (t ^ 2 * ‖a‖ ^ 2) -
        (t * ‖a‖ ^ 2) ^ 2 = 0 by ring, sqrt_zero]
  exact h.2.1

lemma sine_area (ha : a ≠ 0) (hb : b ≠ 0) :
    area a b = ‖a‖ * ‖b‖ * sin (arccos (⟪a, b⟫ / (‖a‖ * ‖b‖))) := by
  have hp := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  rw [area, sin_arccos]
  have e : ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 =
      (‖a‖ * ‖b‖) ^ 2 * (1 - (⟪a, b⟫ / (‖a‖ * ‖b‖)) ^ 2) := by
    rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne'), mul_pow]
  rw [e, sqrt_mul (sq_nonneg _), sqrt_sq hp.le]

/-- Положительная четверть оборота на aᗮ. -/
def J (x : V) := cross g (unitVec a) x

lemma quarter (ha : a ≠ 0) (x : V) (hx : x ≠ 0) (ho : ⟪a, x⟫ = 0) :
    ‖J g a x‖ = ‖x‖ ∧ ⟪J g a x, a⟫ = 0 ∧ ⟪J g a x, x⟫ = 0 ∧
      0 < vol g a x (J g a x) := by
  have e : ‖J g a x‖ = ‖x‖ := by
    rw [J, cross_norm, area, unit_norm ha, unitVec, real_inner_smul_left, ho]
    simp [sqrt_sq (norm_nonneg x)]
  have he : J g a x ≠ 0 := norm_ne_zero_iff.mp (e.trans_ne (norm_ne_zero_iff.mpr hx))
  obtain ⟨_, _, h1, h2, h3⟩ := (spec g (unitVec a) x).resolve_left (fun k ↦ he k.2)
  have hp := inv_pos.mpr (norm_pos_iff.mpr ha)
  rw [unitVec, real_inner_smul_right] at h1
  refine ⟨e, (mul_eq_zero.mp h1).resolve_left hp.ne', h2, ?_⟩
  apply pos_of_mul_pos_right _ hp.le
  convert h3 using 1
  simp only [J, coordinates, unitVec, real_inner_smul_right]
  ring

lemma projection (ha : a ≠ 0) :
    cross g a b = ‖a‖ • J g a (b - (⟪b, a⟫ / ‖a‖ ^ 2) • a) := by
  symm
  apply (by_volume g a b _).mpr
  intro z
  rw [real_inner_smul_left, J, cross_dot]
  simp only [coordinates, unitVec, real_inner_smul_right, inner_sub_right]
  have hn := norm_ne_zero_iff.mpr ha
  field_simp
  ring

#print axioms theorem21_1
#print axioms represent
#print axioms cross_dot
#print axioms projection

end Geometry.Ticket21
