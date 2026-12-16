import Wide.Bridge
import LocalBounds.Certificates.Report

/-! Convert coverage in the new ordering directly to the paper's table
statement, with no assumption about the result of the compiled checker. -/
namespace LocalBounds.Wide
open Certificates
set_option autoImplicit false

def Roots (lo n : Nat) : Prop := ∀ i, lo ≤ i → i < lo+n → Root i

theorem single {i : Nat} (h : Root i) : Roots i 1 := by
  intro j lo hi
  rwa [show j = i by omega]

theorem append {i n m : Nat} (a : Roots i n) (b : Roots (i+n) m) : Roots i (n+m) := by
  intro j lo hi
  by_cases lt : j < i+n
  · exact a j lo lt
  · exact b j (by omega) (by omega)

theorem covered (roots : Roots 0 81) : Covered long longTable := by
  intro x hx ts hz nd many pass
  obtain ⟨p,hp,z,hx⟩ := label_exists long.k x hx
  change p < span at hp
  let i := z % 81
  let u := z / 81
  have xe : Cong (3^57) x ((1+3^(long.k+1)*(i+long.roots*u))*4^p) := by
    change Cong (3^57) x ((1+3^(long.k+1)*(z%81+81*(z/81)))*4^p)
    rwa [Nat.mod_add_div]
  have cl : Cluster (ts.map (p+·)) span 4 := by
    refine ⟨offsets_size nd, by rw [List.length_map]; exact many, ?_⟩
    intro a ha b hb
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    have : t ≤ span := (pass t ht).1
    omega
  have fst : ¬AllSecond (ts.map (p+·)) :=
    fun h => Nat.not_le.mpr hp (h p (List.mem_map.mpr ⟨0,hz,rfl⟩))
  have live : ∀ v ∈ ts.map (p+·), v < span+span ∧
      good 57 ((1+3^(long.k+1)*(i+long.roots*u))*4^v) = true := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    obtain ⟨bound,g⟩ := pass t ht
    change t ≤ span at bound
    refine ⟨by omega,?_⟩
    rw [Nat.pow_add 4 p t, ← Nat.mul_assoc _ (4^p) (4^t),
      ← good_congr (Cong.mul xe (show Cong (3^57) (4^t) (4^t) from rfl))]
    exact g
  obtain ⟨zs,done,inside⟩ :=
    roots i (Nat.zero_le _) (Nat.mod_lt z (by decide)) u _ cl fst live
  let z' := i+81*(u%3^12)
  let r := u/3^12*531441
  have adjusted : Cong (3^57) x ((1+3^(long.k+1)*(z'+long.roots*r))*4^p) := by
    rwa [show z'+long.roots*r = i+long.roots*u by
      change i+81*(u%531441)+81*(u/531441*531441) = i+81*u
      omega]
  have eq : r%3^38 = (u/3^12%3^26)*531441 := by
    unfold r
    rw [show (3:Nat)^38=3^26*531441 by decide,Nat.mul_mod_mul_right]
  rw [← eq] at done
  exact leaf_sound (c:=long) (by decide) hp adjusted hz nd many (fun t ht => (pass t ht).1)
    (fun t ht => inside _ (List.mem_map.mpr ⟨t,ht,rfl⟩)) done

theorem series (h : Roots 0 81) : ExactSeries 4782969 5 57 longPages :=
  long_chain.sound (extract (covered h))

theorem upper_five (h : Roots 0 81) (W L : Nat)
    (hw : W = 9565939 ∨ W = 9565940) (hd : 57 ≤ L ∧ L ≤ 62) : Sharp W L 5 :=
  sharp_of_offsets (close_table (covered h) (by decide) (by decide) tail_long_five)
    (by decide) (by omega) hd.1 (minimal_long (by omega) (by omega))

theorem upper_four (h : Roots 0 81) (W L : Nat)
    (hw : W = 9565939 ∨ W = 9565940) (hd : 63 ≤ L ∧ L ≤ 101) : Sharp W L 4 :=
  sharp_of_offsets (close_table (covered h) (by decide) (by decide) tail_long_four)
    (by decide) (by omega) hd.1 (long_lower (by omega) hd.2)

theorem full (h : Roots 0 81) (W : Nat) (hw : W = 9565939 ∨ W = 9565940) :
    (∀ a, fullCount a W ≤ 4) ∧ 3 ≤ fullCount 0 W := by
  exact ⟨fun a => Nat.le_trans (full_le a W 63)
    ((upper_four h W 63 hw (by decide)).uniform 1 a (by decide)),three_full (by omega)⟩

end LocalBounds.Wide
