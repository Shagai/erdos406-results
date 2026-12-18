import Cantor.FourSteps

/-! When the two delays coincide we have the distances r and 2r.
The sharp growth rate has a cubic equation. -/
noncomputable section
namespace TritCantor.Paired
open Finset Erdos406Lab.Pressure

variable {X : Set Z3} {f : Form} {r i : ℕ} {S T L R : Finset Z3} {t : ℝ}

theorem cubic (ht : DistanceRate 3 1 t) : t^3 = t^2+1 := by
  have ho := rate_one ht
  have e : (t^2-1-1)*t^5=1 := ht.2.2.2
  have eq : (t^3-t^2-1)*(t^4+t^3-t^2+1) = 0 := by linarith only [e]
  have hp : 0 < t^4+t^3-t^2+1 := by
    nlinarith [mul_pos (sub_pos.mpr ho) (show 0 < t^2 by positivity), sq_nonneg (t^2)]
  linarith only [eq_zero_of_ne_zero_of_mul_right_eq_zero hp.ne' eq]

theorem higher (ht : DistanceRate 3 1 t) : (357:ℝ)/250 < t := by
  by_contra! e
  have h := rate_one ht
  have q := mul_le_mul (pow_le_pow_left (by linarith : 0 ≤ t) e 2)
    (sub_le_sub_right e 1) (sub_nonneg.mpr h.le) (by norm_num)
  linarith only [q,cubic ht]

def bit (S : Finset Z3) (i : ℕ) : ℝ := if live S i then 1 else 0

theorem bit_bound (S i) : 0 ≤ bit S i ∧ bit S i ≤ 1 := by
  unfold bit
  split <;> norm_num

theorem bit_mono (h : T ⊆ S) (i : ℕ) : bit T i ≤ bit S i := by
  unfold bit
  split
  · next e => rw [if_pos (available h e)]
  split <;> norm_num

theorem bit_add (bl : Block X r) (hs : ↑S ⊆ X) (hl : L ⊆ S) (hr : R ⊆ S)
    (cross : Cross L R i) : bit L (i+r)+bit R (i+r) ≤ bit S (i+r) := by
  by_cases h : live L (i+r) = true
  · have e := no_both bl (fun _ h => hs (hl h)) (fun _ h => hs (hr h)) cross h
    simpa only [bit,if_neg e,add_zero] using
      (show bit L (i+r)+0 ≤ bit S (i+r) by rw [add_zero]; exact bit_mono hl _)
  · rw [show bit L (i+r) = 0 by simp [bit,h],zero_add]
    exact bit_mono hr _

def pair (t : ℝ) (r : ℕ) (S : Finset Z3) (i : ℕ) :=
  1+(t^2-t)*bit S i+(t-1)*bit S (i+r)

theorem pair_inc (ht : DistanceRate 3 1 t) (h : T ⊆ S) (r i : ℕ) :
    pair t r T i ≤ pair t r S i := by
  have ho := rate_one ht
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bit_mono h _)
    (by nlinarith : 0 ≤ t^2-t))) (mul_le_mul_of_nonneg_left (bit_mono h _) (by linarith))

theorem pair_bound (ht : DistanceRate 3 1 t) (r S i) :
    1 ≤ pair t r S i ∧ pair t r S i ≤ t^2 := by
  have ho := rate_one ht
  have hp : 0 ≤ t^2-t := by nlinarith
  have hq : 0 ≤ t-1 := by linarith
  obtain ⟨a,b⟩ := bit_bound S i
  obtain ⟨c,d⟩ := bit_bound S (i+r)
  unfold pair
  exact ⟨by linarith only [mul_nonneg hp a,mul_nonneg hq c],
    by linarith only [mul_le_mul_of_nonneg_left b hp,mul_le_mul_of_nonneg_left d hq]⟩

theorem roll (ht : DistanceRate 3 1 t) (r S i) :
    t*pair t r S i = t+bit S i+(t^2-t)*bit S (i+r) := by
  unfold pair
  linarith only [congrArg (fun x => x * bit S i) (cubic ht)]

theorem stay (ht : DistanceRate 3 1 t) (r S i) :
    pair t r S (i+r) ≤ t*pair t r S i := by
  rw [roll ht]
  unfold pair
  linarith only [(bit_bound S i).1,
    mul_le_mul_of_nonneg_left (bit_bound S (i+r+r)).2 (sub_nonneg.mpr (rate_one ht).le)]

theorem pair_two (ht : DistanceRate 3 1 t) (br : Block X r) (bk : Block X (r+r))
    (hs : ↑S ⊆ X) (hl : L ⊆ S) (hr : R ⊆ S)
    (cross : Cross L R i) (fork : live S i = true) :
    pair t r L (i+r) + pair t r R (i+r) ≤ t * pair t r S i := by
  rw [roll ht,show bit S i = 1 by simp [bit,fork]]
  have ho := rate_one ht
  have hi := bit_add br hs hl hr cross
  have hj := (bit_add bk hs hl hr cross).trans (bit_bound S _).2
  unfold pair
  rw [Nat.add_assoc i r r]
  linarith only [mul_le_mul_of_nonneg_left hi (by nlinarith : 0 ≤ t^2-t),
    mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr ho.le)]

def chain (t : ℝ) (r : ℕ) (S : Finset Z3) (i n : ℕ) :=
  ∏ j ∈ range n, pair t r S (i+j)

theorem chain_rule (hr : 0 < r) (S : Finset Z3) (i) (t : ℝ) :
    chain t r S i r = chain t r S (i+1) (r-1) * pair t r S i ∧
    chain t r S (i+1) r = chain t r S (i+1) (r-1) * pair t r S (i+r) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  unfold chain
  constructor
  · rw [prod_range_succ',Nat.succ_sub_one,Nat.add_zero]
    congr 1
    apply prod_congr rfl
    intro j _
    rw [show i+(j+1) = i+1+j by omega]
  rw [prod_range_succ,Nat.succ_sub_one,show i+1+k=i+k.succ by omega]

theorem chain_bound (ht : DistanceRate 3 1 t) (r S i n) :
    1 ≤ chain t r S i n ∧ chain t r S i n ≤ (t^2)^n := by
  constructor
  · have h : (∏ _j ∈ range n, (1:ℝ)) ≤ chain t r S i n :=
      prod_le_prod (fun _ _ => zero_le_one) (fun _ _ => (pair_bound ht _ _ _).1)
    simpa using h
  · have h : chain t r S i n ≤ (∏ _j ∈ range n, t^2) :=
      prod_le_prod (fun _ _ => zero_le_one.trans (pair_bound ht _ _ _).1)
        (fun _ _ => (pair_bound ht _ _ _).2)
    simpa using h

theorem chain_move (ht : DistanceRate 3 1 t) (hp : 0 < r) (h : T ⊆ S) (i) :
    chain t r T (i+1) r ≤ chain t r S (i+1) (r-1) * pair t r T (i+r) := by
  rw [(chain_rule hp T i t).2]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (pair_bound ht _ _ _).1)
  exact prod_le_prod (fun _ _ => zero_le_one.trans (pair_bound ht _ _ _).1)
    (fun _ _ => pair_inc ht h _ _)

theorem double_growth (wf : Works f X) (hp : 0 < r) (br : Block X r) (bk : Block X (r+r))
    (ht : DistanceRate 3 1 t) : Growth X t ((t^2)^r) := by
  have ho := ht.2.1
  refine weight_growth wf ho (by positivity) (fun S i => chain t r S i r)
    (fun _ _ => chain_bound ht _ _ _ _) ?_ ?_
  · intro T S i sub
    refine le_trans (chain_move ht hp sub i) ?_
    dsimp only
    rw [(chain_rule hp S i t).1,mul_left_comm t]
    exact mul_le_mul_of_nonneg_left ((pair_inc ht sub _ _).trans (stay ht _ _ _))
      (zero_le_one.trans (chain_bound ht _ _ _ _).1)
  · intro S L R i hs hl hr c e
    refine le_trans (add_le_add (chain_move ht hp hl i) (chain_move ht hp hr i)) ?_
    dsimp only
    rw [← mul_add,(chain_rule hp S i t).1,mul_left_comm t]
    exact mul_le_mul_of_nonneg_left (pair_two ht br bk hs hl hr c e)
      (zero_le_one.trans (chain_bound ht _ _ _ _).1)

end TritCantor.Paired
