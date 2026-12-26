/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Batch

/-!
For any positive length k, 2k-1 blocks suffice to realize any prescribed
square class beyond any starting point. Additional blocks are unrestricted.
-/

open Finset
namespace BlockSquares

/-- After an arbitrary prefix, realize its inverse class with one batch. -/
theorem ordered {k r : ℕ} (hk : 0 < k) (hr : 2*k-1 ≤ r)
    {D : ℕ} (hD : 0 < D) (H : ℕ) :
    ∃ s : ℕ → ℕ, (∀ i < r, H < s i) ∧ (∀ i j, i < j → j < r → s i+k ≤ s j) ∧
      IsSquare (D * ∏ i ∈ range r, run (s i) k) := by
  induction r,hr using Nat.le_induction generalizing D H with
  | base => exact base_family hk hD H
  | succ r _ ih =>
    let x := H+1
    obtain ⟨s,hs,hh,hq⟩ := ih (mul_pos hD (run_pos (by positivity : 0 < x) k)) (x+k)
    let f : ℕ → ℕ := fun i => Nat.casesOn i x s
    have h0 : f 0 = x := rfl
    have h1 (i : ℕ) : f (i+1) = s i := rfl
    refine ⟨f,?_,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact Nat.lt_succ_self _
      | succ i =>
        rw [h1]
        exact lt_trans (by unfold x; omega) (hs i (by omega))
    · intro i j hij hj
      cases j with
      | zero => omega
      | succ j =>
        rw [h1]
        cases i with
        | zero => exact (hs j (by omega)).le
        | succ i =>
          rw [h1]
          exact hh i j (by omega) (by omega)
    · rw [prod_range_succ',h0,mul_comm _ (run x k),← mul_assoc]
      exact hq

/-- Common length version with exact cardinality and prescribed order. -/
theorem common_length {k r : ℕ} (hk : 0 < k) (hr : 2*k-1 ≤ r)
    {D : ℕ} (hD : 0 < D) (H : ℕ) :
    ∃ s : Fin r → ℕ, (∀ i, H < s i) ∧ (∀ i j, i < j → s i+k ≤ s j) ∧
      IsSquare (D * ∏ i, ∏ u ∈ range k, (s i+u)) := by
  obtain ⟨s,hs,hh,hq⟩ := ordered hk hr hD H
  refine ⟨fun i => s i,fun i => hs i i.isLt,fun i j h => hh i j h j.isLt,?_⟩
  rw [Fin.prod_univ_eq_prod_range (fun i => ∏ u ∈ range k, (s i+u)) r]
  exact hq

/-- Infinitude of the ordered tuples themselves, even with arbitrary
prescribed class and minimum starting point. -/
theorem common_infinite {k r : ℕ} (hk : 0 < k) (hr : 2*k-1 ≤ r)
    {D : ℕ} (hD : 0 < D) (H : ℕ) :
    {s : Fin r → ℕ | (∀ i, H < s i) ∧ (∀ i j, i < j → s i+k ≤ s j) ∧
      IsSquare (D * ∏ i, ∏ u ∈ range k, (s i+u))}.Infinite := by
  let i : Fin r := ⟨0,by omega⟩
  intro hf
  obtain ⟨N,hN⟩ := (hf.image (fun s => s i)).bddAbove
  obtain ⟨s,hs,hh,hq⟩ := common_length hk hr hD (max N H)
  have he : s i ≤ N := hN ⟨s,⟨fun j => lt_of_le_of_lt (le_max_right _ _) (hs j),hh,hq⟩,rfl⟩
  have := hs i
  omega

/-- Ulas's square case with a linear threshold and unbounded least entry. -/
theorem ulas (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (hr : 2*k-1 ≤ r) (H : ℕ) :
    {s : Fin r → ℕ | (∀ i, H < s i) ∧ (∀ i j, i < j → s i+k ≤ s j) ∧
      IsSquare (∏ i, ∏ u ∈ range k, (s i+u))}.Infinite := by
  simpa only [one_mul] using common_infinite hk hr (D := 1) zero_lt_one H

end BlockSquares
