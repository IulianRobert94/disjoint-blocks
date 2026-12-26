/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Rectangle

open Finset
namespace BlockSquares

variable {T k i j D H e : ℕ}

lemma choose_batch (hk : 0 < k) (hD : 0 < D) (H : ℕ) :
    ∃ T e : ℕ, H < T ∧ scale k ∣ T ∧ e ≤ 1 ∧ IsSquare (D * batch T k e) := by
  let A := scale k
  have ha : 0 < A := scale_pos k
  let M := D*(H+1)^2
  have hl : H < A*M := by
    have hh : H+1 ≤ (H+1)^2 := by nlinarith
    exact (lt_add_one H).trans_le (hh.trans ((Nat.le_mul_of_pos_left _ hD).trans
      (Nat.le_mul_of_pos_left _ ha)))
  by_cases hs : Even k ∧ ¬ IsSquare D
  · obtain ⟨T,ht,hd,hz⟩ := pell_shift hD hs.2 (by positivity : 0 < k^2) ha H
    refine ⟨T,1,ht,hd,le_rfl,?_⟩
    have hq : IsSquare (batch T k 0) := by
      rw [grid_exact hd hk]
      exact (even_power _ hs.1).mul square_of_power
    apply remove_square (by omega : 0 < T)
    rw [show T^2 * (D * batch T k 1) = D*T*(T*batch T k 1) by ring,
      corner hd hk,← mul_assoc]
    exact hz.mul hq
  · refine ⟨A*M,0,hl,dvd_mul_right _ _,zero_le_one,?_⟩
    rw [grid_exact (dvd_mul_right (scale k) M) hk,Nat.mul_div_cancel_left _ ha,← mul_assoc]
    refine IsSquare.mul ?_ square_of_power
    rcases Nat.even_or_odd k with he|ho
    · exact (show IsSquare D by by_contra hn; exact hs ⟨he,hn⟩).mul (even_power _ he)
    · exact odd_twist ho

/-- Uniform height threshold so distinct denominators give separated blocks. -/
def cutoff (k H : ℕ) := (2*k)^2*(2*k+H+1)

lemma offset_le (hk : 0 < k) (he : e ≤ 1) (i : ℕ) : offset k e i ≤ k := by
  unfold offset; split_ifs <;> omega

lemma above (hk : 0 < k) (hT : cutoff k H < T) (ht : scale k ∣ T)
    (hi : i ∈ Ico 1 (2*k)) (e : ℕ) : H < first T k e i := by
  have hi' := mem_Ico.mp hi
  have hu : i ≤ (2*k)^2 := by nlinarith
  have hh : i*H ≤ cutoff k H := Nat.mul_le_mul hu (by omega)
  have he := Nat.mul_div_cancel' (label ht hi)
  have hd : H < T/i := (Nat.mul_lt_mul_left hi'.1).mp (by rw [he]; exact hh.trans_lt hT)
  exact hd.trans_le (Nat.le_add_right _ _)

lemma gap (hk : 0 < k) (he : e ≤ 1) (hT : cutoff k H < T) (ht : scale k ∣ T)
    (hi : i ∈ Ico 1 (2*k)) (hj : j ∈ Ico 1 (2*k)) (hij : i < j) :
    first T k e j + k ≤ first T k e i := by
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  have hh : i*j*(2*k) ≤ cutoff k H := by
    unfold cutoff
    rw [sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul hi'.2.le hj'.2.le) (by omega)
  have h1 : i*j*(T/i) = j*T := by
    rw [Nat.mul_comm i j,mul_assoc,Nat.mul_div_cancel' (label ht hi)]
  have h2 : i*j*(T/j) = i*T := by
    rw [mul_assoc,Nat.mul_div_cancel' (label ht hj)]
  have hg : T/j+2*k ≤ T/i := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hi'.1 hj'.1)
    rw [Nat.mul_add,h1,h2]
    have hl := Nat.mul_le_mul_right T hij
    rw [Nat.succ_mul] at hl
    omega
  have := offset_le hk he j
  unfold first
  omega

lemma batch_reindex (hk : 0 < k) (T e : ℕ) :
    batch T k e =
      ∏ j ∈ range (2*k-1), run (first T k e (2*k-1-j)) k := by
  rw [batch,prod_Ico_eq_prod_range]
  rw [← prod_range_reflect (fun j => run (first T k e (1+j)) k)]
  apply prod_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [show 1+(2*k-1-1-j) = 2*k-1-j by omega]

/-- Initial family of exactly 2k-1 ordered blocks. -/
lemma base_family (hk : 0 < k) (hD : 0 < D) (H : ℕ) :
    ∃ s : ℕ → ℕ, (∀ i < 2*k-1, H < s i) ∧
      (∀ i j, i < j → j < 2*k-1 → s i+k ≤ s j) ∧
      IsSquare (D * ∏ i ∈ range (2*k-1), run (s i) k) := by
  obtain ⟨T,e,hT,ht,he,hs⟩ := choose_batch hk hD (cutoff k H)
  rw [batch_reindex hk] at hs
  have hm (i : ℕ) (hi : i < 2*k-1) : 2*k-1-i ∈ Ico 1 (2*k) :=
    mem_Ico.mpr ⟨by omega,by omega⟩
  exact ⟨fun i => first T k e (2*k-1-i),fun i hi => above hk hT ht (hm i hi) e,
    fun i j hij hj => gap hk he hT ht (hm j hj) (hm i (by omega)) (by omega),hs⟩

end BlockSquares
