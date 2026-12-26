/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import CommonLength

/-!
Prescribed multisets of bounded lengths. The repeated length acts as a
final group of blocks, so no prescribed spatial order is asserted.
-/
open Finset
namespace BlockSquares

variable {L r D : ℕ} {d : Fin r → ℕ}

lemma frequent (hd : ∀ i, 0 < d i ∧ d i ≤ L) (hr : L*(L-1) < r) :
    ∃ k : ℕ, 0 < k ∧ 2*k-1 ≤ (univ.filter (fun i => d i = k)).card := by
  let S := Ico 1 (L+1)
  have he : (∑ k ∈ S, (univ.filter (fun i => d i = k)).card) = r := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
    · simp
    · intro i _
      exact mem_Ico.mpr ⟨(hd i).1,Nat.lt_succ_of_le (hd i).2⟩
  have hh : (∑ k ∈ S, (2*k-2)) = L*(L-1) := by
    unfold S
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel]
    simp only [show ∀ j : ℕ, 2*(1+j)-2 = j*2 by intro j;omega]
    rw [← sum_mul,sum_range_id_mul_two]
  by_contra! h
  have hu : (∑ k ∈ S, (univ.filter (fun i => d i = k)).card) ≤
      ∑ k ∈ S, (2*k-2) := by
    apply sum_le_sum
    intro k hk
    have := h k (mem_Ico.mp hk).1
    omega
  omega

/-- An entire subfamily of the same length can be used to adjust the
square class of any other prescribed blocks. -/
theorem mixed_of_repeated (hd : ∀ i, 0 < d i ∧ d i ≤ L)
    {k : ℕ} (hk : 0 < k) (hm : 2*k-1 ≤ (univ.filter (fun i => d i = k)).card)
    (hD : 0 < D) (H : ℕ) :
    ∃ s : Fin r → ℕ, (∀ i, H < s i) ∧
      (∀ i j, i ≠ j → s i+d i ≤ s j ∨ s j+d j ≤ s i) ∧
      IsSquare (D * ∏ i, ∏ u ∈ range (d i), (s i+u)) := by
  let S := univ.filter (fun i => d i = k)
  let f := fun i : Fin r => H+1+i.val*L
  let X := H+1+r*L
  have hf (i) : f i + d i ≤ X := by
    have hu := Nat.mul_le_mul_right L i.isLt
    rw [Nat.succ_mul] at hu
    unfold f X
    have := hd i
    omega
  have ho {i j : Fin r} (h : i < j) : f i + d i ≤ f j := by
    have hu := Nat.mul_le_mul_right L (show i.val+1 ≤ j.val from h)
    rw [Nat.succ_mul] at hu
    unfold f
    have := hd i
    omega
  let P := ∏ i ∈ Sᶜ, run (f i) (d i)
  have hp : 0 < P := prod_pos fun i _ => run_pos (by unfold f; omega) _
  let e := (S.orderIsoOfFin (k := S.card) rfl).symm
  obtain ⟨g,hg,hgo,hq⟩ := common_length hk hm (mul_pos hD hp) X
  let s := fun i : Fin r => if hi : i ∈ S then g (e ⟨i,hi⟩) else f i
  have ha (i) (hi : i ∈ S) : s i = g (e ⟨i,hi⟩) := by simp [s,hi]
  have hb (i) (hi : i ∉ S) : s i = f i := by simp [s,hi]
  have hc (i) (hi : i ∈ S) : d i = k := (mem_filter.mp hi).2
  have hz (i) (hi : i ∈ S) : X < s i := by rw [ha i hi]; exact hg _
  have hs {i j} (hij : i < j) (hi : i ∈ S) (hj : j ∈ S) : s i + d i ≤ s j := by
    rw [ha i hi,ha j hj,hc i hi]
    exact hgo _ _ (e.strictMono (show (⟨i,hi⟩ : S) < ⟨j,hj⟩ from hij))
  refine ⟨s,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ S
    · have := hz i hi
      unfold X at this
      omega
    · rw [hb i hi]
      unfold f
      omega
  · intro i j h
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · exact (lt_or_gt_of_ne h).imp (fun h => hs h hi hj) (fun h => hs h hj hi)
      · rw [hb j hj]
        exact Or.inr ((hf j).trans (hz i hi).le)
    · rw [hb i hi]
      by_cases hj : j ∈ S
      · exact Or.inl ((hf i).trans (hz j hj).le)
      · rw [hb j hj]
        exact (lt_or_gt_of_ne h).imp (fun h => ho h) (fun h => ho h)
  · change IsSquare (D * ∏ i, run (s i) (d i))
    have h1 : (∏ i ∈ Sᶜ, run (s i) (d i)) = P := by
      apply prod_congr rfl
      intro i hi
      rw [hb i (mem_compl.mp hi)]
    have h2 : (∏ i ∈ S, run (s i) (d i)) = ∏ j, run (g j) k := by
      rw [prod_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl),
        ← e.toEquiv.prod_comp (fun j => run (g j) k)]
      apply prod_congr rfl
      intro i _
      rw [ha i.val i.property,hc i.val i.property]
      rfl
    rw [← prod_compl_mul_prod S,h1,h2,← mul_assoc]
    exact hq

/-- Every length list with more than L(L-1) blocks and maximum length L
can be realized in the prescribed square class beyond any starting point. -/
theorem mixed_length (hd : ∀ i, 0 < d i ∧ d i ≤ L) (hr : L*(L-1) < r)
    (hD : 0 < D) (H : ℕ) :
    ∃ s : Fin r → ℕ, (∀ i, H < s i) ∧
      (∀ i j, i ≠ j → s i+d i ≤ s j ∨ s j+d j ≤ s i) ∧
      IsSquare (D * ∏ i, ∏ u ∈ range (d i), (s i+u)) := by
  obtain ⟨k,hk,hm⟩ := frequent hd hr
  exact mixed_of_repeated hd hk hm hD H

end BlockSquares
