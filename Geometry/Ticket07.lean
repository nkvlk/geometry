module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.Fintype.EquivFin

set_option linter.style.header false

/-!
# Билет 7. Независимость размерности от выбора базиса

Сборник, с. 17–18 (PDF 18–19). K — произвольное поле, V — пространство над K.
Индексы векторов живут в типах ι и κ. Конечность исходного базиса даёт
`[Fintype ι]`. Конечность второй системы в теореме 7.3 нужно доказать.

* `extract_basis` — выделение базиса из порождающей системы.
* `exchange` — замена вектора по формуле (7.1).
* `insert_family` — последовательные замены с сохранением уже вставленных векторов.
* `independent_bound` и `theorem7_3` — оценка числа векторов и равенство размеров.
-/

public section

open Module Submodule Set

namespace Geometry.Ticket07

variable {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ## 7.1. Просматриваем индексы по одному -/

/-- После каждого шага выбранные векторы независимы и выражают все просмотренные.
По критерию билета 6 добавляем только векторы вне уже построенной оболочки. -/
lemma select_independent (K : Type*) [Field K] [Module K V] (v : ι → V) (s : Finset ι) :
    ∃ t : Finset ι, t ⊆ s ∧ LinearIndepOn K v (t : Set ι) ∧
      ∀ i ∈ s, v i ∈ span K (v '' (t : Set ι)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨t, hts, ht, covered⟩ := ih
    by_cases hi : v i ∈ span K (v '' (t : Set ι))
    · -- Вектор уже выражается через выбранные. Оставляем t без изменений.
      refine ⟨t, hts.trans (Finset.subset_insert _ _), ht, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact covered j hj
    · refine ⟨insert i t, Finset.insert_subset_insert i hts, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact ht.insert hi
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact subset_span ⟨j, Finset.mem_insert_self _ _, rfl⟩
        · apply span_mono _ (covered j hj)
          exact Set.image_mono (show (t : Set ι) ⊆ ↑(insert i t : Finset ι) from
            Finset.subset_insert _ _)

/-- Утверждение 7.1. Каждый вектор исходной системы лежит в новой оболочке.
Так как исходная система порождает V, новая оболочка совпадает с V. -/
theorem extract_basis [Finite ι] (v : ι → V) (hv : span K (range v) = ⊤) :
    ∃ (s : Finset ι) (b : Basis (↥s) K V), ∀ i, b i = v i := by
  let := Fintype.ofFinite ι
  obtain ⟨s, _, hs, covered⟩ := select_independent K v Finset.univ
  have full : ⊤ ≤ span K (range ((s : Set ι).domRestrict v)) := by
    rw [Set.range_domRestrict, ← hv]
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact covered i (Finset.mem_univ _)
  have li : LinearIndependent K ((s : Set ι).domRestrict v) := hs
  exact ⟨s, Basis.mk li full, fun i ↦ congrFun (Basis.coe_mk li full) i⟩

/-- Если все порождающие векторы нулевые, выбранный базис пуст, а V = {0}. -/
lemma zero_generators (v : ι → V) (hv : span K (range v) = ⊤) (hz : ∀ i, v i = 0) :
    (∀ x : V, x = 0) ∧ Nonempty (Basis Empty K V) := by
  have trivial : ∀ x : V, x = 0 := by
    have le : span K (range v) ≤ ⊥ := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      simp [hz i]
    intro x
    rw [hv] at le
    simpa using (le (mem_top : x ∈ (⊤ : Submodule K V)))
  have li : LinearIndependent K (fun _ : Empty ↦ (0 : V)) := by
    apply linearIndependent_iff'.mpr
    intro _ _ _ i
    exact i.elim
  refine ⟨trivial, ⟨Basis.mk li ?_⟩⟩
  intro x _
  rw [trivial x]
  exact zero_mem _

/-! ## 7.2. Замена одного базисного вектора

`b.repr w i` — коэффициент λᵢ разложения w. В записи `Function.update b j w`
значение b j заменено на w, остальные позиции остались прежними.
-/

section Exchange

variable [Fintype ι] [DecidableEq ι] (b : Basis ι K V) (j : ι) (w : V)

/-- Отделяем j-е слагаемое в разложении по исходному базису. -/
lemma split_repr (v : V) :
    b.repr v j • b j + ∑ i ∈ Finset.univ.erase j, b.repr v i • b i = v :=
  (Finset.add_sum_erase _ (fun i ↦ b.repr v i • b i) (Finset.mem_univ j)).trans (b.sum_repr v)

/-- (7.1) Делить можно именно потому, что λⱼ ≠ 0. -/
lemma solve_for (hj : b.repr w j ≠ 0) :
    b j = (b.repr w j)⁻¹ • (w - ∑ i ∈ Finset.univ.erase j, b.repr w i • b i) := by
  rw [← eq_sub_iff_add_eq.mpr (split_repr b j w), inv_smul_smul₀ hj]

/-- Выносим j-е слагаемое в комбинации по изменённой системе. -/
lemma split_update (c : ι → K) :
    ∑ i, c i • Function.update b j w i =
      c j • w + ∑ i ∈ Finset.univ.erase j, c i • b i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- Подставляем (7.1) в разложение v. Получаем коэффициенты μⱼ/λⱼ при w
и μᵢ − (μⱼ/λⱼ)λᵢ при остальных векторах. -/
lemma new_coordinates (hj : b.repr w j ≠ 0) (v : V) :
    let a := b.repr v j / b.repr w j
    a • w + ∑ i ∈ Finset.univ.erase j, (b.repr v i - a * b.repr w i) • b i = v := by
  dsimp only
  have old := split_repr b j v
  rw [solve_for b j w hj, smul_smul, smul_sub] at old
  simp only [div_eq_mul_inv, sub_smul, mul_smul, Finset.sum_sub_distrib,
    ← Finset.smul_sum]
  simp only [mul_smul] at old
  rw [← add_sub_assoc, add_sub_right_comm]
  exact old

end Exchange

section BasisCriterion

variable [Finite ι] [DecidableEq ι] (b : Basis ι K V) (j : ι) (w : V)

lemma update_spans (hj : b.repr w j ≠ 0) :
    ⊤ ≤ span K (range (Function.update b j w)) := by
  let := Fintype.ofFinite ι
  intro v _
  let a := b.repr v j / b.repr w j
  apply (mem_span_range_iff_exists_fun K).mpr
  refine ⟨Function.update (fun i ↦ b.repr v i - a * b.repr w i) j a, ?_⟩
  rw [split_update, Function.update_self]
  refine Eq.trans ?_ (new_coordinates b j w hj v)
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- Разлагаем нулевую комбинацию новых векторов по старому базису.
Её коэффициенты равны νⱼλⱼ и νᵢ + νⱼλᵢ. -/
lemma update_independent (hj : b.repr w j ≠ 0) :
    LinearIndependent K (Function.update b j w) := by
  let := Fintype.ofFinite ι
  apply Fintype.linearIndependent_iff.mpr
  intro ν hν
  rw [split_update] at hν
  let c := Function.update (fun i ↦ ν i + ν j * b.repr w i) j (ν j * b.repr w j)
  have old : ∑ i, c i • b i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have rest : ∑ i ∈ Finset.univ.erase j, c i • b i =
        ∑ i ∈ Finset.univ.erase j, (ν i + ν j * b.repr w i) • b i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [c, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [rest, show c j = ν j * b.repr w j from Function.update_self ..]
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [add_left_comm, ← smul_add, split_repr, add_comm]
    exact hν
  have hc := Fintype.linearIndependent_iff.mp b.linearIndependent c old
  have product : ν j * b.repr w j = 0 := by simpa [c] using hc j
  have zero_j := (mul_eq_zero.mp product).resolve_right hj
  intro i
  by_cases hi : i = j
  · exact hi.symm ▸ zero_j
  · simpa [c, hi, zero_j] using hc i

/-- Утверждение 7.2. Независимость и порождение дают базис по критерию 6.2. -/
theorem exchange (hj : b.repr w j ≠ 0) :
    ∃ b' : Basis ι K V, ⇑b' = Function.update b j w :=
  ⟨Basis.mk (update_independent b j w hj) (update_spans b j w hj), Basis.coe_mk _ _⟩

end BasisCriterion

/-! ## 7.3. Последовательные замены (с. 18)

Множество s хранит индексы уже введённых w. Переставлять базис для записи
их в начале не требуется. Важно, чтобы все они оставались среди его векторов.
-/

section Insertion

variable [Finite ι] (b : Basis ι K V) {w : κ → V} (hw : LinearIndependent K w)
include hw

/-- Если все ненулевые коэффициенты приходились бы на уже занятые позиции,
то w k лежал бы в оболочке предыдущих векторов. При s = ∅ это означало бы w k = 0. -/
lemma free_position (s : Set κ) {k : κ} (hk : k ∉ s) :
    ∃ j, b.repr (w k) j ≠ 0 ∧ b j ∉ w '' s := by
  let := Fintype.ofFinite ι
  by_contra no
  apply hw.notMem_span_image hk
  rw [← b.sum_repr (w k)]
  apply Submodule.sum_mem
  intro j _
  by_cases hj : b.repr (w k) j = 0
  · rw [hj, zero_smul]
    exact zero_mem _
  · have mem : b j ∈ w '' s := by
      by_contra outside
      exact no ⟨j, hj, outside⟩
    exact Submodule.smul_mem _ _ (subset_span mem)

include b

/-- Вставляем по одному все векторы с индексами из s. Случай пустого множества
соответствует нулю замен. На каждом шаге применяем именно утверждение 7.2. -/
theorem insert_family (s : Finset κ) :
    ∃ b' : Basis ι K V, w '' (s : Set κ) ⊆ range b' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨b, by simp⟩
  | @insert k s hk ih =>
    obtain ⟨c, kept⟩ := ih
    obtain ⟨j, hj, free⟩ := free_position c hw (s : Set κ) (k := k) hk
    obtain ⟨d, hd⟩ := exchange c j (w k) hj
    refine ⟨d, ?_⟩
    rw [hd, Finset.coe_insert, Set.image_insert_eq]
    apply Set.insert_subset
    · exact ⟨j, Function.update_self ..⟩
    · intro x hx
      obtain ⟨i, rfl⟩ := kept hx
      have ne : i ≠ j := by
        intro eq
        exact free (eq ▸ hx)
      exact ⟨i, Function.update_of_ne ne ..⟩

/-- Следствие в конце билета. Остановившись после последней замены,
получаем базис, содержащий всю конечную независимую систему. -/
theorem extend_basis [Finite κ] : ∃ c : Basis ι K V, range w ⊆ range c := by
  let := Fintype.ofFinite κ
  simpa using insert_family b hw Finset.univ

end Insertion

section Counting

variable [Fintype ι] (b : Basis ι K V) {w : κ → V} (hw : LinearIndependent K w)
include b hw

/-- После n замен все n позиций заняты разными векторами w. -/
lemma full_after_n (s : Finset κ) (hs : s.card = Fintype.card ι) :
    span K (w '' (s : Set κ)) = ⊤ := by
  classical
  obtain ⟨c, hc⟩ := insert_family b hw s
  have subset : s.image w ⊆ Finset.univ.image c := by
    intro x hx
    obtain ⟨j, hj⟩ := hc (by simpa using hx : x ∈ w '' (s : Set κ))
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have equal := Finset.eq_of_subset_of_card_le subset (by
    rw [Finset.card_image_of_injective _ c.injective, Finset.card_univ,
      Finset.card_image_of_injective _ hw.injective, hs])
  have same : w '' (s : Set κ) = range c := by
    simpa using congrArg (fun t : Finset V ↦ (t : Set V)) equal
  rw [same, c.span_eq]

/-- Нельзя выбрать n + 1 независимых векторов. После n вставок следующий
вектор выражался бы через предыдущие. Доказательство работает и при n = 0. -/
lemma independent_bound (s : Finset κ) : s.card ≤ Fintype.card ι := by
  by_contra! h
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (le_of_lt h)
  have strict : ¬ s ⊆ t := fun sub ↦
    (not_lt_of_ge ((Finset.card_le_card sub).trans ht.le)) h
  obtain ⟨k, _, hk⟩ := Finset.not_subset.mp strict
  apply hw.notMem_span_image (s := (t : Set κ)) hk
  rw [full_after_n b hw t ht]
  exact mem_top

omit [Fintype ι] in
/-- Из бесконечного семейства можно было бы выбрать n + 1 индексов. -/
lemma independent_finite [Finite ι] : Finite κ := by
  let := Fintype.ofFinite ι
  by_contra! h
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq κ (Fintype.card ι + 1)
  exact (Nat.not_succ_le_self _) (hs ▸ independent_bound b hw s)

/-- Оценка для всей конечной независимой системы. -/
lemma independent_card_le [Fintype κ] : Fintype.card κ ≤ Fintype.card ι := by
  simpa using independent_bound b hw Finset.univ

/-- При равенстве числа векторов размерности независимая система сама базис. -/
theorem basis_of_full_size [Fintype κ] (h : Fintype.card κ = Fintype.card ι) :
    ∃ c : Basis κ K V, ⇑c = w := by
  have full : span K (range w) = ⊤ := by
    simpa using full_after_n b hw Finset.univ (by simpa)
  exact ⟨Basis.mk hw full.ge, Basis.coe_mk _ _⟩

omit hw [Fintype ι] in
/-- Теорема 7.3. Любой другой базис конечен и имеет столько же векторов.
Равномощность выражена существованием биекции индексов. -/
theorem theorem7_3 [Finite ι] (c : Basis κ K V) : Finite κ ∧ Nonempty (κ ≃ ι) := by
  let := Fintype.ofFinite ι
  have fin := independent_finite b c.linearIndependent
  let := Fintype.ofFinite κ
  have upper := independent_card_le b c.linearIndependent
  have lower := independent_card_le c b.linearIndependent
  exact ⟨fin, ⟨Fintype.equivOfCardEq (le_antisymm upper lower)⟩⟩

end Counting

#print axioms extract_basis
#print axioms exchange
#print axioms independent_bound
#print axioms theorem7_3


end Geometry.Ticket07
