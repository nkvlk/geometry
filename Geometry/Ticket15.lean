module

public import Geometry.Ticket07
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Sum.Order

-- Загружаем доказательство приватной леммы о расстоянии для #print axioms.
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

/-!
# Билет 15. Ортогонализация и проекции

Сборник, с. 32–34 (PDF 33–35). Работаем над ℝ, полнота V не требуется.
Индексы в упорядоченном базисе можно нумеровать с нуля. Вместо j ≤ m
для предыдущих векторов при построении i-го вектора пишем j < i.
-/

@[expose] public section

noncomputable section

open Module Submodule Set
open scoped RealInnerProductSpace InnerProductSpace

namespace Geometry.Ticket15

variable {V ι κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ## 15.1. Проекция на прямую -/

/-- (15.1) Для нулевого v формулу в доказательстве не используем. -/
def line (u v : V) : V := (⟪u, v⟫ / ⟪v, v⟫) • v

/-- Подставляем произвольного кандидата a • v и решаем скалярное уравнение. -/
lemma line_iff (u : V) {v : V} (hv : v ≠ 0) (a : ℝ) :
    ⟪u - a • v, v⟫ = 0 ↔ a = ⟪u, v⟫ / ⟪v, v⟫ := by
  have pos : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr hv
  rw [inner_sub_left, real_inner_smul_left, sub_eq_zero, eq_div_iff pos.ne']
  exact eq_comm

theorem theorem15_1 (u : V) {v : V} (hv : v ≠ 0) :
    ∃! p : V, p ∈ span ℝ {v} ∧ ⟪u - p, v⟫ = 0 := by
  refine ⟨line u v, ⟨mem_span_singleton.mpr ⟨_, rfl⟩, (line_iff u hv _).mpr rfl⟩, ?_⟩
  rintro p ⟨hp, ho⟩
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hp
  rw [(line_iff u hv a).mp ho]
  rfl

/-- Скалярное произведение суммы с eⱼ. Все слагаемые, кроме j-го, равны нулю. -/
lemma isolate (e : ι → V) (s : Finset ι) (a : ι → ℝ) {j : ι} (hj : j ∈ s)
    (orth : ∀ i ∈ s, i ≠ j → ⟪e i, e j⟫ = 0) :
    ⟪∑ i ∈ s, a i • e i, e j⟫ = a j * ⟪e j, e j⟫ := by
  rw [sum_inner, Finset.sum_eq_single_of_mem j hj, real_inner_smul_left]
  intro i hi hne
  rw [real_inner_smul_left, orth i hi hne, mul_zero]

/-- Нулевую линейную комбинацию умножаем скалярно на каждый eⱼ. -/
theorem orthogonal_independent {e : ι → V} (nz : ∀ i, e i ≠ 0)
    (orth : ∀ i j, i ≠ j → ⟪e i, e j⟫ = 0) : LinearIndependent ℝ e := by
  apply linearIndependent_iff'.mpr
  intro s a h j hj
  have eq := isolate e s a hj (fun i _ hne ↦ orth i j hne)
  rw [h, inner_zero_left] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_right (real_inner_self_pos.mpr (nz j)).ne'

/-! ## 15.2. Построение по формуле (15.2) -/

section Recursion

variable [Fintype ι] [LinearOrder ι]

/-- Сумма проекций u на предыдущие векторы. Для первого вектора сумма пуста. -/
def previous (u : V) (e : ι → V) (i : ι) : V :=
  ∑ j ∈ Finset.univ.filter (· < i), line u (e j)

/-- Заполняем позиции по возрастанию. Новое значение никак не меняет
уже установленные формулы, поскольку в них участвуют только меньшие индексы. -/
lemma build_steps (u : ι → V) :
    ∃ e : ι → V, ∀ i, e i = u i - previous (u i) e i := by
  suffices ∀ s : Finset ι, ∃ e : ι → V, ∀ i ∈ s, e i = u i - previous (u i) e i by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0, by simp⟩
  | insert k s last ih =>
    obtain ⟨e, he⟩ := ih
    let d := Function.update e k (u k - previous (u k) e k)
    refine ⟨d, ?_⟩
    intro i hi
    have le : i ≤ k := (Finset.mem_insert.mp hi).elim Eq.le (fun h ↦ (last i h).le)
    have unchanged : previous (u i) d i = previous (u i) e i := by
      apply Finset.sum_congr rfl
      intro j hj
      have ne := ((Finset.mem_filter.mp hj).2.trans_le le).ne
      simp only [d, Function.update_of_ne ne]
    rw [unchanged]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Function.update_self ..
    · exact (Function.update_of_ne (last i hi).ne ..).trans (he i hi)

/-- Сумма проекций принадлежит любой оболочке, содержащей предыдущие eⱼ. -/
lemma previous_mem {U : Submodule ℝ V} {e : ι → V} {i : ι} (x : V)
    (earlier : ∀ j < i, e j ∈ U) : previous x e i ∈ U := by
  apply U.sum_mem
  intro j hj
  exact U.smul_mem _ (earlier j (Finset.mem_filter.mp hj).2)

variable {u e : ι → V} (step : ∀ i, e i = u i - previous (u i) e i)
include step

/-- Линейные оболочки совпадают для каждого начального отрезка S.
Сначала выражаем eᵢ через исходные векторы, затем переносим сумму вправо. -/
lemma step_span (S : Set ι) (lower : IsLowerSet S) :
    span ℝ (e '' S) = span ℝ (u '' S) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [step i]
      exact sub_mem (subset_span ⟨i, hi, rfl⟩)
        (previous_mem _ (fun j hj ↦ ih j hj (lower hj.le hi)))
  · apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    rw [← sub_add_cancel (u i) (previous (u i) e i), ← step i]
    exact add_mem (subset_span ⟨i, hi, rfl⟩) (previous_mem _ fun j hj ↦
      subset_span ⟨j, lower hj.le hi, rfl⟩)

/-- Если остаток нулевой, то uᵢ выражается через предыдущие uⱼ. -/
lemma remainder_ne (hu : LinearIndependent ℝ u) (i : ι) : e i ≠ 0 := by
  intro hi
  have eq := step i
  rw [hi, eq_comm, sub_eq_zero] at eq
  apply hu.notMem_span_image (s := Set.Iio i) (lt_irrefl i)
  rw [← step_span step _ (IsLowerSet.Iio i), eq]
  exact previous_mem _ fun j hj ↦ subset_span ⟨j, hj, rfl⟩

/-- Умножаем (15.2) на eⱼ при j < i. Индукция устраняет недиагональные
слагаемые, а ненулевой квадрат длины eⱼ позволяет сократить знаменатель. -/
lemma step_orthogonal (hu : LinearIndependent ℝ u) :
    ∀ i j, i ≠ j → ⟪e i, e j⟫ = 0 := by
  have below : ∀ i j, j < i → ⟪e i, e j⟫ = 0 := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro j hj
      let s := Finset.univ.filter (· < i)
      have off : ∀ k ∈ s, k ≠ j → ⟪e k, e j⟫ = 0 := by
        intro k hk ne
        rcases lt_or_gt_of_ne ne with lt | gt
        · rw [real_inner_comm]
          exact ih j hj k lt
        · exact ih k (Finset.mem_filter.mp hk).2 j gt
      have nz := (real_inner_self_pos.mpr (remainder_ne step hu j)).ne'
      rw [step i, inner_sub_left]
      unfold previous line
      rw [isolate e s _ (by simp [s, hj] : j ∈ s) off, div_mul_cancel₀ _ nz, sub_self]
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [real_inner_comm]
    exact below j i lt
  · exact below i j gt

end Recursion

/-- Делим каждый ненулевой вектор на его длину. -/
def unitVec (x : V) : V := ‖x‖⁻¹ • x

lemma unit_norm {x : V} (hx : x ≠ 0) : ‖unitVec x‖ = 1 := by
  rw [unitVec, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma unit_span {e : ι → V} (hn : ∀ i, e i ≠ 0) (S : Set ι) :
    span ℝ ((fun i ↦ unitVec (e i)) '' S) = span ℝ (e '' S) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact Submodule.smul_mem _ _ (subset_span ⟨i, hi, rfl⟩)
  · apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have eq : ‖e i‖ • unitVec (e i) = e i := smul_inv_smul₀ (norm_ne_zero_iff.mpr (hn i)) _
    rw [← eq]
    exact Submodule.smul_mem _ _ (subset_span ⟨i, hi, rfl⟩)

lemma unit_orthonormal {e : ι → V} (hn : ∀ i, e i ≠ 0)
    (ho : ∀ i j, i ≠ j → ⟪e i, e j⟫ = 0) : Orthonormal ℝ (fun i ↦ unitVec (e i)) := by
  refine ⟨fun i ↦ unit_norm (hn i), ?_⟩
  intro i j ne
  simp only [unitVec, real_inner_smul_left, real_inner_smul_right, ho i j ne, mul_zero]

/-- Применяем доказанное на с. 32 следствие к ортонормированной системе. -/
lemma on_independent {g : ι → V} (hg : Orthonormal ℝ g) : LinearIndependent ℝ g :=
  orthogonal_independent hg.ne_zero fun _ _ ne ↦ hg.inner_eq_zero ne

/-- У ортонормированного начала нет проекций на предыдущие оси.
Этот факт понадобится для вычисления размерности дополнения. -/
lemma fixed_start [Fintype ι] [LinearOrder ι] {u e : ι → V}
    (step : ∀ i, e i = u i - previous (u i) e i)
    {S : Set ι} (lower : IsLowerSet S) (norms : ∀ i ∈ S, ‖u i‖ = 1)
    (orth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪u i, u j⟫ = 0) :
    ∀ i ∈ S, unitVec (e i) = u i := by
  have keep : ∀ i ∈ S, e i = u i := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi
      have zero : previous (u i) e i = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have lt := (Finset.mem_filter.mp hj).2
        have mem := lower lt.le hi
        rw [ih j lt mem, line, orth i hi j mem lt.ne', zero_div, zero_smul]
      rw [step, zero, sub_zero]
  intro i hi
  rw [keep i hi, unitVec, norms i hi, inv_one, one_smul]

/-- Теорема 15.2. У каждого начального отрезка S сохраняется оболочка.
В частности, можно брать S = {i | i ≤ j}. Последнее условие фиксирует уже
ортонормированное начало базиса, как требуется в конце билета. -/
theorem theorem15_2 [Finite ι] [LinearOrder ι] (u : Basis ι ℝ V) :
    ∃ g : Basis ι ℝ V, Orthonormal ℝ g ∧
      (∀ S : Set ι, IsLowerSet S → span ℝ (g '' S) = span ℝ (u '' S)) ∧
      ∀ S : Set ι, IsLowerSet S → (∀ i ∈ S, ‖u i‖ = 1) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪u i, u j⟫ = 0) → ∀ i ∈ S, g i = u i := by
  let := Fintype.ofFinite ι
  obtain ⟨e, step⟩ := build_steps (⇑u)
  have hn := remainder_ne step u.linearIndependent
  have ho := step_orthogonal step u.linearIndependent
  let g := fun i ↦ unitVec (e i)
  have onb : Orthonormal ℝ g := unit_orthonormal hn ho
  have same : ∀ S : Set ι, IsLowerSet S → span ℝ (g '' S) = span ℝ (u '' S) :=
    fun S hS ↦ (unit_span hn S).trans (step_span step S hS)
  have full : span ℝ (range g) = ⊤ := by
    simpa [u.span_eq] using same univ (by intro i j _ _; trivial)
  refine ⟨Basis.mk (on_independent onb) full.ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨onb, same, fun _ hs ↦ fixed_start step hs⟩

/-! ## 15.3. Разложение по подпространству и его ортогональному дополнению -/

/-- Проверяем определение (15.3) напрямую. Нулевой вектор удовлетворяет всем
уравнениям. Вместе с x и y им удовлетворяет любая комбинация x + a • y. -/
lemma perp_closed (U : Submodule ℝ V) :
    (∀ u ∈ U, ⟪(0 : V), u⟫ = 0) ∧
    ∀ x y : V, (∀ u ∈ U, ⟪x, u⟫ = 0) → (∀ u ∈ U, ⟪y, u⟫ = 0) →
      ∀ a : ℝ, ∀ u ∈ U, ⟪x + a • y, u⟫ = 0 := by
  refine ⟨fun _ _ ↦ inner_zero_left _, ?_⟩
  intro x y hx hy a u hu
  rw [inner_add_left, real_inner_smul_left, hx u hu, hy u hu, mul_zero, add_zero]

section Projection

variable [Fintype κ] (g : κ → V) (v : V)

/-- (15.5) Проекция по ортонормированному базису U. -/
def projection : V := ∑ i, ⟪v, g i⟫ • g i

lemma projection_mem : projection g v ∈ span ℝ (range g) :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (subset_span (mem_range_self i))

/-- Сначала проверяем ортогональность остатка каждому базисному вектору. -/
lemma projection_residual (hg : Orthonormal ℝ g) (j : κ) :
    ⟪v - projection g v, g j⟫ = 0 := by
  rw [inner_sub_left, projection, isolate g _ _ (Finset.mem_univ j)
    (fun _ _ h ↦ hg.inner_eq_zero h), real_inner_self_eq_norm_sq,
    hg.norm_eq_one, one_pow, mul_one, sub_self]

omit [Fintype κ] in
/-- Затем берём произвольную линейную комбинацию. В записи Mathlib вектор
из U стоит в первом аргументе скалярного произведения. -/
lemma perp_iff [Finite κ] (z : V) :
    z ∈ (span ℝ (range g))ᗮ ↔ ∀ i, ⟪z, g i⟫ = 0 := by
  let := Fintype.ofFinite κ
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h i
    rw [real_inner_comm]
    exact h _ (subset_span (mem_range_self i))
  · intro h x hx
    obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).mp hx
    rw [real_inner_comm, inner_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_smul_right, h i, mul_zero]

/-- Любой вектор пересечения U и Uᗮ ортогонален себе. -/
lemma intersection_zero {U : Submodule ℝ V} {x : V} (hx : x ∈ U) (hz : x ∈ Uᗮ) :
    x = 0 :=
  inner_self_eq_zero.mp ((U.mem_orthogonal x).mp hz x hx)

/-- (15.4) Приравниваем два разложения. Разность компонент из U есть
противоположная разность компонент из Uᗮ, поэтому обе разности нулевые. -/
lemma decomposition_unique {U : Submodule ℝ V} {x y z t : V} (hx : x ∈ U) (hz : z ∈ Uᗮ)
    (hy : y ∈ U) (ht : t ∈ Uᗮ) (eq : x + z = y + t) : x = y ∧ z = t := by
  have diff : x - y = t - z := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm t y, eq]
  have zero := intersection_zero (U.sub_mem hx hy)
    (show x - y ∈ Uᗮ by rw [diff]; exact Uᗮ.sub_mem ht hz)
  exact ⟨sub_eq_zero.mp zero, (sub_eq_zero.mp (diff.symm.trans zero)).symm⟩

omit [Fintype κ] in
/-- Теорема 15.3. Условия hg и hU задают ортонормированный базис U в V.
Конкретное разложение из (15.5) служит свидетелем существования. -/
theorem theorem15_3 [Finite κ] (U : Submodule ℝ V) (hg : Orthonormal ℝ g)
    (hU : span ℝ (range g) = U) :
    ∃! p : V × V, p.1 ∈ U ∧ p.2 ∈ Uᗮ ∧ v = p.1 + p.2 := by
  let := Fintype.ofFinite κ
  subst U
  have hp := projection_mem g v
  have hz := (perp_iff g _).mpr (projection_residual g v hg)
  refine ⟨(projection g v, v - projection g v), ⟨hp, hz, (add_sub_cancel _ _).symm⟩, ?_⟩
  rintro ⟨x, z⟩ ⟨hx, hzo, he⟩
  obtain ⟨a, b⟩ := decomposition_unique hx hzo hp hz
    (he.symm.trans (add_sub_cancel _ _).symm)
  exact Prod.ext a b

/-- В любом разложении (15.4) компонента из U вычисляется именно по (15.5). -/
lemma projection_eq (hg : Orthonormal ℝ g) {x z : V}
    (hx : x ∈ span ℝ (range g)) (hz : z ∈ (span ℝ (range g))ᗮ) (he : v = x + z) :
    x = ∑ i, ⟪v, g i⟫ • g i :=
  (decomposition_unique hx hz (projection_mem g v)
    ((perp_iff g _).mpr (projection_residual g v hg))
    (he.symm.trans (add_sub_cancel _ _).symm)).1

end Projection

/-! ## Следствие. Размерность ортогонального дополнения

Представим n позиций как два последовательных блока длины r и n − r.
Левый блок содержит заданный базис U, правый даст базис Uᗮ.
-/

section Complement

variable {n r : ℕ} (b : Basis (Fin n) ℝ V) {g : Fin r → V} (hg : Orthonormal ℝ g)
include b hg

/-- Дополняем g по следствию из билета 7, затем нумеруем векторы g первыми.
Биекция f с образом отмечает занятые позиции. Осталось ровно n − r позиций. -/
lemma ordered_extension :
    ∃ c : Basis (Fin r ⊕ₗ Fin (n - r)) ℝ V, ∀ i, c (toLex (.inl i)) = g i := by
  classical
  obtain ⟨u, hu⟩ := Ticket07.extend_basis b (on_independent hg)
  choose f hf using fun i ↦ hu (mem_range_self i)
  have inj : Function.Injective f := by
    intro i j eq
    apply (on_independent hg).injective
    rw [← hf i, ← hf j, eq]
  let first := Equiv.ofInjective f inj
  have count : Fintype.card {i // i ∉ range f} = n - r := by
    rw [Fintype.card_subtype_compl (· ∈ range f), ← Fintype.card_congr first,
      Fintype.card_fin, Fintype.card_fin]
  let last := (Fintype.equivFinOfCardEq count).symm
  let perm : Fin r ⊕ₗ Fin (n - r) ≃ Fin n :=
    ofLex.trans ((Equiv.sumCongr first last).trans (Equiv.sumCompl (· ∈ range f)))
  refine ⟨u.reindex perm.symm, ?_⟩
  intro i
  rw [Basis.reindex_apply]
  exact hf i

/-- После ортогонализации первый блок остаётся без изменений. -/
lemma orthonormal_extension :
    ∃ c : Basis (Fin r ⊕ₗ Fin (n - r)) ℝ V,
      Orthonormal ℝ c ∧ ∀ i, c (toLex (.inl i)) = g i := by
  obtain ⟨u, hu⟩ := ordered_extension b hg
  obtain ⟨c, hc, _, keep⟩ := theorem15_2 u
  let S : Set (Fin r ⊕ₗ Fin (n - r)) := range (fun i ↦ toLex (.inl i))
  have lower : IsLowerSet S := by
    rintro _ x h ⟨i, rfl⟩
    change Fin r ⊕ Fin (n - r) at x
    cases x with
    | inl j => exact ⟨j, rfl⟩
    | inr j => exact ((Sum.Lex.inl_lt_inr i j).not_ge h).elim
  have hn : ∀ i ∈ S, ‖u i‖ = 1 := by
    rintro _ ⟨i, rfl⟩
    rw [hu, hg.norm_eq_one]
  have ho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪u i, u j⟫ = 0 := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [hu, hu]
    exact hg.inner_eq_zero (fun eq ↦ h (by rw [eq]))
  exact ⟨c, hc, fun i ↦ (keep S lower hn ho _ ⟨i, rfl⟩).trans (hu i)⟩

/-- В размерности n у дополнения к U с ортонормированным базисом длины r
есть базис длины n − r. По 7.3 это и есть размерность. -/
theorem complement_dimension (U : Submodule ℝ V) (hU : span ℝ (range g) = U) :
    Nonempty (Basis (Fin (n - r)) ℝ ↥(Uᗮ)) := by
  subst U
  obtain ⟨c, hc, first⟩ := orthonormal_extension b hg
  let last := fun j : Fin (n - r) ↦ toLex (Sum.inr (α := Fin r) j)
  let h := ⇑c ∘ last
  have li : LinearIndependent ℝ h :=
    c.linearIndependent.comp last (toLex.injective.comp Sum.inr_injective)
  have same : span ℝ (range h) = (span ℝ (range g))ᗮ := by
    apply le_antisymm
    · -- Каждый из последних векторов перпендикулярен каждому из первых.
      apply span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply (perp_iff g _).mpr
      intro i
      rw [← first i]
      exact hc.inner_eq_zero (Sum.Lex.inl_lt_inr i j).ne'
    · -- В разложении z по c первые r коэффициентов равны нулю.
      intro z hz
      have zero (i : Fin r) : c.repr z (toLex (.inl i)) = 0 := by
        let k : Fin r ⊕ₗ Fin (n - r) := toLex (.inl i)
        have eq := isolate (⇑c) Finset.univ (c.repr z) (Finset.mem_univ k)
          (fun _ _ ne ↦ hc.inner_eq_zero ne)
        rw [c.sum_repr, real_inner_self_eq_norm_sq, hc.norm_eq_one, one_pow, mul_one] at eq
        rw [← eq, show c k = g i from first i]
        exact (perp_iff g z).mp hz i
      have expansion := c.sum_repr z
      rw [← toLex.sum_comp (fun i ↦ c.repr z i • c i), Fintype.sum_sum_type] at expansion
      simp only [zero, zero_smul, Finset.sum_const_zero, zero_add] at expansion
      exact (mem_span_range_iff_exists_fun ℝ).mpr
        ⟨fun j ↦ c.repr z (last j), expansion⟩
  rw [← same]
  exact ⟨Basis.span li⟩

end Complement

/-- Если U = {0}, то в формуле проекции сумма пуста. -/
lemma zero_projection (g : Fin 0 → V) (v : V) : projection g v = 0 := by
  simp [projection]

/-- Если U = V, остаток принадлежит и U, и Uᗮ. -/
lemma full_projection [Fintype ι] {g : ι → V} (hg : Orthonormal ℝ g)
    (full : span ℝ (range g) = ⊤) (v : V) : v - projection g v = 0 := by
  apply intersection_zero (U := span ℝ (range g)) _
    ((perp_iff g _).mpr (projection_residual g v hg))
  rw [full]
  exact mem_top

#print axioms theorem15_1
#print axioms theorem15_2
#print axioms theorem15_3
#print axioms complement_dimension


end Geometry.Ticket15
