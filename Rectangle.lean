/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import PellShift

/-!
Each off-axis factor T + i*j occurs once from its row and once from
its column. One corner shift permits an arbitrary square class.
-/
open Finset
namespace BlockSquares

/-- Product of k consecutive integers starting at x. -/
def run (x k : ℕ) := ∏ t ∈ range k, (x+t)

/-- Product of the nonzero row and column labels. -/
def scale (k : ℕ) := ∏ i ∈ Ico 1 (2*k), i

/-- All entries away from the zero row. -/
def rectangle (T k : ℕ) :=
  ∏ i ∈ Ico 1 k, ∏ j ∈ Ico k (2*k), (T+i*j)

/-- The optional corner correction is applied only at label k. -/
def offset (k e i : ℕ) : ℕ := if i < k then k else if i = k then e else 0

def first (T k e i : ℕ) := T/i + offset k e i

def batch (T k e : ℕ) :=
  ∏ i ∈ Ico 1 (2*k), run (first T k e i) k

variable {T k i D : ℕ}

lemma scale_pos (k : ℕ) : 0 < scale k :=
  prod_pos fun _ hi => (mem_Ico.mp hi).1

lemma label (ht : scale k ∣ T) (hi : i ∈ Ico 1 (2*k)) : i ∣ T :=
  dvd_trans (dvd_prod_of_mem (fun j => j) hi) ht

lemma run_pos {x : ℕ} (hx : 0 < x) (k : ℕ) : 0 < run x k :=
  prod_pos fun t _ => by omega

lemma scale_run (hd : i ∣ T) (b k : ℕ) :
    i^k * run (T/i+b) k = ∏ j ∈ Ico b (b+k), (T+i*j) := by
  rw [prod_Ico_eq_prod_range,Nat.add_sub_cancel_left,run,
    ← show (∏ _t ∈ range k, i) = i^k by rw [prod_const,card_range],← prod_mul_distrib]
  apply prod_congr rfl
  intro t _
  rw [add_assoc,Nat.mul_add,Nat.mul_div_cancel' hd]

lemma grid (ht : scale k ∣ T) (hk : 0 < k) :
    (scale k)^k * batch T k 0 = T^k * (rectangle T k)^2 := by
  let f := fun i => i^k * run (first T k 0 i) k
  have ha : (scale k)^k * batch T k 0 = ∏ i ∈ Ico 1 (2*k), f i := by
    rw [scale,← prod_pow,batch,← prod_mul_distrib]
  have h1 : (∏ i ∈ Ico 1 k, f i) = rectangle T k := by
    apply prod_congr rfl
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have h := label ht (i := i) (mem_Ico.mpr ⟨hl,by omega⟩)
    simpa only [f,first,offset,ite_eq_left hu,two_mul] using scale_run h k k
  have h2 : (∏ j ∈ Ico k (2*k), f j) = T^k * rectangle T k := by
    have hn : (Ico k (2*k)).card = k := by rw [Nat.card_Ico]; omega
    unfold rectangle
    rw [prod_comm,← show (∏ _j ∈ Ico k (2*k), T) = T^k by rw [prod_const,hn],
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    have h := label ht (i := j) (mem_Ico.mpr ⟨by omega,hu⟩)
    have h0 : f j = ∏ i ∈ Ico 0 k, (T+i*j) := by
      simpa only [f,first,offset,ite_eq_right (not_lt.mpr hl),ite_self,
        add_zero,zero_add,mul_comm j] using scale_run h 0 k
    rw [h0,← prod_Ico_consecutive _ (by decide : 0 ≤ 1) hk]
    simp
  rw [ha,← prod_Ico_consecutive f hk (by omega : k ≤ 2*k),h1,h2]
  ring

lemma grid_exact (ht : scale k ∣ T) (hk : 0 < k) :
    batch T k 0 = (T / scale k)^k * (rectangle T k)^2 := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (scale_pos k) k)
  rw [grid ht hk,← mul_assoc,← mul_pow,Nat.mul_div_cancel' ht]

lemma one_shift (x k : ℕ) : x * run (x+1) k = (x+k) * run x k := by
  have ha : run x (k+1) = run x k * (x+k) := prod_range_succ _ _
  have hb : run x (k+1) = run (x+1) k * x := by
    rw [run,prod_range_succ',run]
    simp only [add_zero,add_assoc,add_comm 1]
  rw [mul_comm,mul_comm (x+k),← ha,hb]

lemma corner (ht : scale k ∣ T) (hk : 0 < k) :
    T * batch T k 1 = (T+k^2) * batch T k 0 := by
  have hi : k ∈ Ico 1 (2*k) := mem_Ico.mpr ⟨hk,by omega⟩
  have hd := label ht hi
  have ha : T * run (first T k 1 k) k = (T+k^2) * run (first T k 0 k) k := by
    have hx := congrArg (fun x : ℕ => k*x) (one_shift (T/k) k)
    simp only [← mul_assoc,Nat.mul_add,Nat.mul_div_cancel' hd] at hx
    simpa only [first,offset,lt_self_iff_false,ite_false,ite_true,add_zero,sq] using hx
  have he :
      (∏ i ∈ (Ico 1 (2*k)).erase k, run (first T k 1 i) k) =
        ∏ i ∈ (Ico 1 (2*k)).erase k, run (first T k 0 i) k := by
    apply prod_congr rfl
    intro i h
    simp only [first,offset,ite_eq_right (mem_erase.mp h).1]
  rw [batch,batch,← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun i => run (first T k 0 i) k) hi,
    ← mul_assoc,ha,mul_assoc,he]

end BlockSquares
