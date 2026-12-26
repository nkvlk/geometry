module

public import Geometry.Ticket19
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.LinearCombination
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

/-!
# Билет 20. Непрерывная деформация одноимённых базисов (с. 41–42)

Индексы произвольны и конечны. Выбор первого индекса в каждом блоке
задаёт порядок исключения. Для пути от I к A сразу используем параметр s из (20.2).
-/

@[expose] public section
noncomputable section

open Matrix Set Module Real
open Geometry.Ticket19

namespace Geometry.Ticket20

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


/-! ## 1. Конечные последовательности прибавлений строк -/

/-- Один шаг есть умножение слева на I + c Eᵢⱼ. -/
inductive Rows : Matrix ι ι ℝ → Matrix ι ι ℝ → Prop
  | refl (A : Matrix ι ι ℝ) : Rows A A
  | step {A B : Matrix ι ι ℝ} {i j : ι} (h : i ≠ j) (c : ℝ)
      (rest : Rows (transvection i j c * A) B) : Rows A B

variable {A B C : Matrix ι ι ℝ}

lemma Rows.trans (h : Rows A B) (k : Rows B C) : Rows A C := by
  induction h with
  | refl => exact k
  | step ne c _ ih => exact .step ne c (ih k)

lemma shear_det {i j : ι} (h : i ≠ j) (c : ℝ) :
    (transvection i j c).det = 1 := by
  rw [← updateRow_eq_transvection, det_updateRow_add_smul_self _ h, det_one]

lemma Rows.det_eq (h : Rows A B) : B.det = A.det := by
  induction h with
  | refl => rfl
  | step ne c _ ih => rw [ih, det_mul, shear_det ne, one_mul]

/-- Если на активных строках S уже стоят нули вне S, матрица блочно
треугольная. Из невырожденности всей матрицы следует невырожденность блока. -/
lemma block_ne (s : Finset ι) (nz : A.det ≠ 0)
    (zeros : ∀ i ∈ s, ∀ j ∉ s, A i j = 0) :
    (A.submatrix (fun i : ↥s ↦ i.val) (fun j : ↥s ↦ j.val)).det ≠ 0 := by
  let e := Equiv.sumCompl (fun i ↦ i ∈ s)
  let f := fun i : ↥s ↦ i.val
  let g := fun i : {i // i ∉ s} ↦ i.val
  have blocks : reindex e.symm e.symm A =
      fromBlocks (A.submatrix f f) 0 (A.submatrix g f) (A.submatrix g g) := by
    ext i j
    cases i <;> cases j
    · rfl
    · rename_i a b
      exact zeros a a.property b b.property
    · rfl
    · rfl
  have eq := det_reindex_self e.symm A
  rw [blocks, det_fromBlocks_zero₁₂] at eq
  intro bad
  exact nz (eq.symm.trans (by rw [show (A.submatrix f f).det = 0 from bad, zero_mul]))

/-- Если ведущий элемент нулевой, прибавляем строку с ненулевым элементом
в том же столбце. Строки за пределами блока не меняются. -/
lemma pivot (s : Finset ι) (p : ι) (hp : p ∈ s) (nz : A.det ≠ 0)
    (zeros : ∀ i ∈ s, ∀ j ∉ s, A i j = 0) :
    ∃ B, Rows A B ∧ B p p ≠ 0 ∧ (∀ i ∈ s, ∀ j ∉ s, B i j = 0) ∧
      ∀ i ∉ s, ∀ j, B i j = A i j := by
  by_cases h : A p p ≠ 0
  · exact ⟨A, .refl _, h, zeros, fun _ _ _ ↦ rfl⟩
  have ex : ∃ k ∈ s, A k p ≠ 0 := by
    by_contra! no
    apply block_ne s nz zeros
    exact det_eq_zero_of_column_eq_zero ⟨p, hp⟩ fun i ↦ no i i.property
  obtain ⟨k, hk, good⟩ := ex
  have ne : p ≠ k := fun eq ↦ h (eq.symm ▸ good)
  refine ⟨_, .step ne 1 (.refl _), ?_, ?_, ?_⟩
  · simpa [not_ne_iff.mp h] using good
  · intro i hi j hj
    by_cases e : i = p
    · subst i
      rw [transvection_mul_apply_same, zeros p hp j hj, zeros k hk j hj, mul_zero, add_zero]
    · rw [transvection_mul_apply_of_ne _ _ _ _ e, zeros i hi j hj]
  · intro i hi j
    exact transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; contradiction) _ _

/-- Вычитаем из каждой выбранной строки кратное ведущей. -/
lemma clear_column (p : ι) (s : Finset ι) (hp : p ∉ s) :
    ∃ B, Rows A B ∧ ∀ i j, B i j =
      if i ∈ s then A i j - (A i p / A p p) * A p j else A i j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A, .refl _, by simp⟩
  | @insert k s hk ih =>
    simp only [Finset.mem_insert, not_or] at hp
    obtain ⟨ne, hs⟩ := hp
    obtain ⟨B, r, val⟩ := ih hs
    refine ⟨_, r.trans (.step (Ne.symm ne) (-(A k p / A p p)) (.refl _)), ?_⟩
    intro i j
    by_cases e : i = k
    · subst i
      simp [val, hk, hs, sub_eq_add_neg]
    · simp [transvection_mul_apply_of_ne _ _ _ _ e, e, val]

/-! ## 2. Прямой и обратный ход -/

/-- Обратный ход. Строки с индексами из s уже диагональны.
Каждая из них меняет в строке p ровно один элемент. -/
lemma clear_row (s : Finset ι) (p : ι) (hp : p ∉ s)
    (diag : ∀ i ∈ s, ∀ j, j ≠ i → A i j = 0) (nz : A.det ≠ 0) :
    ∃ B, Rows A B ∧ (∀ i, i ≠ p → ∀ j, B i j = A i j) ∧
      ∀ j, B p j = if j ∈ s then 0 else A p j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A, .refl _, fun _ _ _ ↦ rfl, by simp⟩
  | @insert k s hk ih =>
    have ne : p ≠ k := fun eq ↦ hp (eq.symm ▸ Finset.mem_insert_self k s)
    have dk := diag k (Finset.mem_insert_self _ _)
    have good : A k k ≠ 0 := by
      intro bad
      apply nz
      apply det_eq_zero_of_row_eq_zero k
      intro j
      by_cases e : j = k
      · rwa [e]
      · exact dk j e
    obtain ⟨B, r, same, val⟩ := ih (fun h ↦ hp (Finset.mem_insert_of_mem h))
      (fun i hi ↦ diag i (Finset.mem_insert_of_mem hi))
    refine ⟨_, r.trans (.step ne (-(B p k / A k k)) (.refl _)), ?_, ?_⟩
    · intro i hi j
      rw [transvection_mul_apply_of_ne _ _ _ _ hi, same i hi]
    · intro j
      rw [transvection_mul_apply_same, same k ne.symm]
      by_cases e : j = k
      · subst j
        rw [neg_mul, div_mul_cancel₀ _ good, add_neg_cancel,
          ite_eq_left (Finset.mem_insert_self _ _)]
      · simp [dk j e, val, e]

/-- Нулевой блок слева от активных строк сохраняется. После прямого шага
работаем с меньшим блоком, затем на выходе из рекурсии убираем верхние элементы. -/
lemma eliminate (s : Finset ι) (nz : A.det ≠ 0)
    (zeros : ∀ i ∈ s, ∀ j ∉ s, A i j = 0) :
    ∃ B, Rows A B ∧ (∀ i ∈ s, ∀ j, j ≠ i → B i j = 0) ∧
      ∀ i ∉ s, ∀ j, B i j = A i j := by
  induction s using Finset.induction_on generalizing A with
  | empty => exact ⟨A, .refl _, by simp, fun _ _ _ ↦ rfl⟩
  | @insert p s hp ih =>
    obtain ⟨B, r, pivot_ne, zb, sb⟩ := pivot _ p (Finset.mem_insert_self _ _) nz zeros
    obtain ⟨C, r', val⟩ := clear_column (A := B) p s hp
    have zc : ∀ i ∈ s, ∀ j ∉ s, C i j = 0 := by
      intro i hi j hj
      rw [val, ite_eq_left hi]
      by_cases e : j = p
      · rw [e, div_mul_cancel₀ _ pivot_ne, sub_self]
      · have out : j ∉ insert p s := by simp [e, hj]
        rw [zb i (Finset.mem_insert_of_mem hi) j out,
          zb p (Finset.mem_insert_self _ _) j out, mul_zero, sub_zero]
    obtain ⟨D, rd, diag, sd⟩ := ih (by rwa [(r.trans r').det_eq]) zc
    have total := (r.trans r').trans rd
    obtain ⟨E, re, se, row⟩ := clear_row s p hp diag (by rwa [total.det_eq])
    refine ⟨E, total.trans re, ?_, ?_⟩
    · intro i hi j hj
      rcases Finset.mem_insert.mp hi with eq | inside
      · subst i
        rw [row]
        split
        · rfl
        · rename_i h
          rw [sd p hp, val, ite_eq_right hp, zb p (Finset.mem_insert_self _ _) j (by simp [hj, h])]
      · rw [se i (by rintro rfl; contradiction), diag i inside j hj]
    · intro i hi j
      have out : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
      rw [se i (by rintro rfl; simp at hi), sd i out, val, ite_eq_right out, sb i hi]

/-- (20.2) Конечная последовательность шагов и положительное произведение dᵢ. -/
lemma diagonalize (pos : 0 < A.det) :
    ∃ d : ι → ℝ, Rows A (diagonal d) ∧ 0 < ∏ i, d i := by
  obtain ⟨D, h, hd, _⟩ := eliminate Finset.univ pos.ne' (by simp)
  have eq : D = diagonal (fun i ↦ D i i) := by
    ext i j
    by_cases e : i = j
    · simp [e]
    · rw [diagonal_apply_ne _ e, hd i (Finset.mem_univ _) j (Ne.symm e)]
  rw [eq] at h
  exact ⟨_, h, by rw [← det_diagonal, h.det_eq]; exact pos⟩

/-! ## 3. Поворот двух строк -/

/-- Умножение слева на блок поворота в плоскости p,q. -/
def turn (p q : ι) (a : ℝ) (A : Matrix ι ι ℝ) :=
  (A.updateRow p (cos a • A p + (-sin a) • A q)).updateRow q
    (sin a • A p + cos a • A q)

lemma turn_det (p q : ι) (ne : p ≠ q) (a : ℝ) (A : Matrix ι ι ℝ) :
    (turn p q a A).det = A.det := by
  have swap : (A.updateRow p (A q)).updateRow q (A p) =
      A.submatrix (Equiv.swap p q) id := by
    ext i j
    by_cases h : i = p
    · subst i
      simp [ne]
    by_cases k : i = q
    · subst i
      simp
    rw [updateRow_ne k, updateRow_ne h, submatrix_apply,
      Equiv.swap_apply_of_ne_of_ne h k, id_eq]
  unfold turn
  rw [det_updateRow_add, det_updateRow_smul, det_updateRow_smul,
    updateRow_comm _ ne, updateRow_comm _ ne, det_updateRow_add, det_updateRow_add]
  simp only [det_updateRow_smul, updateRow_eq_self, updateRow_comm A ne.symm (A p) (A q),
    updateRow_comm A ne.symm (A p) (A p),
    swap, det_permute, Equiv.Perm.sign_swap ne, det_updateRow_eq_zero ne,
    det_updateRow_eq_zero ne.symm]
  push_cast
  linear_combination A.det * sin_sq_add_cos_sq a

omit [Fintype ι] in
lemma turn_zero (p q : ι) (A : Matrix ι ι ℝ) : turn p q 0 A = A := by
  simp [turn]

def flip (p q : ι) (d : ι → ℝ) (i : ι) := if i = p ∨ i = q then -d i else d i

omit [Fintype ι] in
lemma turn_pi (p q : ι) (d : ι → ℝ) :
    turn p q π (diagonal d) = diagonal (flip p q d) := by
  ext i j
  by_cases k : i = q
  · subst i
    simp [turn, flip, diagonal_apply]
    split <;> simp
  by_cases h : i = p
  · subst i
    simp [turn, flip, diagonal_apply, k]
    split <;> simp
  simp [turn, flip, k, h, diagonal_apply]

omit [Fintype ι] in
lemma entries_turn {P : ℝ → Matrix ι ι ℝ} (h : Entries P) (p q : ι) :
    Entries (fun t ↦ turn p q (t * π) (P t)) := by
  intro i j
  have angle : ContinuousOn (fun t : ℝ ↦ t * π) (Icc 0 1) :=
    continuousOn_id.mul continuousOn_const
  by_cases k : i = q
  · subst i
    simp only [turn, updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((Real.continuous_sin.comp_continuousOn angle).mul (h p j )).add
      ((Real.continuous_cos.comp_continuousOn angle).mul (h q j))
  by_cases l : i = p
  · subst i
    simp only [turn, updateRow_ne k, updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((Real.continuous_cos.comp_continuousOn angle).mul (h p j )).add
      ((Real.continuous_sin.comp_continuousOn angle).neg.mul (h q j))
  simp only [turn, updateRow_ne k, updateRow_ne l]
  exact h i j

/-! ## 4. Меняем все множители одновременно, от s = 0 до s = 1 -/

def Accessible (A : Matrix ι ι ℝ) : Prop :=
  ∃ P : ℝ → Matrix ι ι ℝ, P 0 = 1 ∧ P 1 = A ∧ Entries P ∧
    ∀ t ∈ Icc (0 : ℝ) 1, 0 < (P t).det

lemma positive_diagonal (d : ι → ℝ) (hd : ∀ i, 0 < d i) : Accessible (diagonal d) := by
  refine ⟨fun t ↦ diagonal (fun i ↦ t * d i + (1 - t)), ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro i j
    by_cases h : i = j
    · subst j
      simp only [diagonal_apply_eq]
      exact (continuousOn_id.mul continuousOn_const).add (continuousOn_const.sub continuousOn_id)
    · simp only [diagonal_apply_ne _ h]
      exact continuousOn_const
  · intro t ht
    rw [det_diagonal]
    apply Finset.prod_pos
    intro i _
    rcases ht.1.eq_or_lt with h | h
    · simp [← h]
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hd i)) (sub_nonneg.mpr ht.2)

/-- Попарное снятие минусов. Единственный минус невозможен по знаку произведения.
Каждая пара исчезает при повороте на π, а определитель пути не меняется. -/
lemma signed_diagonal (d : ι → ℝ) (pos : 0 < ∏ i, d i) : Accessible (diagonal d) := by
  suffices ∀ s : Finset ι, (∀ i ∉ s, 0 < d i) → Accessible (diagonal d) by
    exact this Finset.univ (by simp)
  intro s
  induction s using Finset.strongInductionOn generalizing d
  · rename_i s ih
    intro outside
    have nz (i : ι) : d i ≠ 0 := by
      intro hi
      exact pos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    by_cases all : ∀ i, 0 < d i
    · exact positive_diagonal d all
    push Not at all
    obtain ⟨p, hp⟩ := all
    have pin : p ∈ s := Classical.byContradiction fun h ↦ hp.not_gt (outside p h)
    have pair : ∃ q, q ≠ p ∧ d q ≤ 0 := by
      by_contra! h
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)] at pos
      exact pos.not_ge (mul_nonpos_of_nonpos_of_nonneg hp
        (Finset.prod_pos (fun i hi ↦ h i (Finset.mem_erase.mp hi).1)).le)
    obtain ⟨q, ne, hq⟩ := pair
    have prod : 0 < ∏ i, flip p q d i := by
      rw [← det_diagonal, ← turn_pi, turn_det _ _ ne.symm, det_diagonal]
      exact pos
    have out : ∀ i ∉ (s.erase p).erase q, 0 < flip p q d i := by
      intro i hi
      by_cases ep : i = p
      · subst i
        simpa [flip] using lt_of_le_of_ne hp (nz p)
      by_cases eq : i = q
      · subst i
        simpa [flip] using lt_of_le_of_ne hq (nz q)
      simp [ep, eq] at hi
      simpa [flip, ep, eq] using outside i hi
    have lt := lt_of_le_of_lt (Finset.erase_subset q (s.erase p))
      (Finset.erase_ssubset pin)
    obtain ⟨P, start, finish, cont, good⟩ := ih _ lt _ prod out
    refine ⟨fun t ↦ turn p q (t * π) (P t), ?_, ?_, entries_turn cont p q, ?_⟩
    · dsimp only
      rw [zero_mul, turn_zero, start]
    · dsimp only
      rw [one_mul, finish, turn_pi]
      congr 1
      funext i
      unfold flip
      split <;> simp
    · intro t ht
      rw [turn_det _ _ ne.symm]
      exact good t ht

/-- От диагонали к A возвращаемся в обратном порядке. Обратная операция
есть Tᵢⱼ(−c), в пути она заменяется на Tᵢⱼ(−tc). -/
lemma Rows.lift (r : Rows A B) (h : Accessible B) : Accessible A := by
  induction r with
  | refl => exact h
  | @step A B i j ne c _ ih =>
    obtain ⟨P, start, finish, cont, good⟩ := ih h
    refine ⟨fun t ↦ transvection i j (-(t * c)) * P t, ?_, ?_, ?_, ?_⟩
    · simp [start]
    · dsimp only
      rw [one_mul, finish, ← Matrix.mul_assoc,
        transvection_mul_transvection_same _ _ ne, neg_add_cancel,
        transvection_zero, Matrix.one_mul]
    · intro a b
      by_cases e : a = i
      · subst a
        simp only [transvection_mul_apply_same]
        exact (cont i b).add ((continuousOn_id.mul continuousOn_const).neg.mul (cont j b))
      · simp only [transvection_mul_apply_of_ne _ _ _ _ e]
        exact cont a b
    · intro t ht
      rw [det_mul, shear_det ne, one_mul]
      exact good t ht

lemma matrix_path (pos : 0 < A.det) : Accessible A := by
  obtain ⟨d, r, hd⟩ := diagonalize pos
  exact r.lift (signed_diagonal d hd)

/-- Теорема 20.1. Необходимость получена в билете 19. Путь строим в
координатах E, а затем переходим к произвольному вспомогательному базису H. -/
theorem theorem20_1 {V : Type*} [AddCommGroup V] [Module ℝ V] (H E F : Basis ι ℝ V) :
    (∃ P, Deformation H E F P) ↔ SameOrientation E F := by
  constructor
  · rintro ⟨P, h⟩
    exact theorem19_1 h
  · intro pos
    obtain ⟨P, start, finish, cont, good⟩ := matrix_path (A := E.toMatrix F) pos
    apply (reference_iff E H E F).mp
    exact ⟨P, start.trans E.toMatrix_self.symm, finish, fun t ht ↦ (good t ht).ne', cont⟩

#print axioms diagonalize
#print axioms signed_diagonal
#print axioms theorem20_1


end Geometry.Ticket20
