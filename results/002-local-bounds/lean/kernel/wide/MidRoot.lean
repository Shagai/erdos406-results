import Wide.MidSound
import LocalBounds.Certificates.Report

/-! Complete multiplier coverage through digit 57 for the 125000 span. -/
namespace LocalBounds.Wide.Mid
open Certificates
set_option autoImplicit false

def matchesRoot (i : Nat) (pts : Kernel.Points) (xs : Data) : Bool :=
  proper 9565938 xs && sameRows (seed 11 i pts) (sideRows true (sideRows false .nil xs) xs)

def Root (i : Nat) : Prop :=
  ∀ u ps, Cluster ps 125000 3 →
    (∀ t ∈ ps, t < 302147 ∧ good 57 ((1+3^(short.k+1)*(i+short.roots*u))*4^t) = true) →
    Accounted (i+2187*(u%3^6)) (u/3^6) ps

theorem root {all pts : Kernel.Points} {i : Nat} {xs : Data}
    (scanAll : Kernel.Segment 0 302147 all)
    (kept : Kernel.sieve (i%81) all = pts)
    (eq : matchesRoot i pts xs = true)
    (checked : Handles 6 i 2187 xs) : Root i := by
  obtain ⟨p,h⟩ := (Bool.and_eq_true _ _).mp eq
  obtain ⟨ok,ord,_⟩ := proper_sound p
  intro u ps cl live
  apply checked ok ord u ps cl
  intro t ht
  have eqAll : anchors short = all := by
    obtain ⟨a⟩ := scanAll
    rw [mpow_eq] at a
    exact a
  have eqRows : seed 11 i (anchors short) = sideRows true (sideRows false .nil xs) xs := by
    rw [eqAll, ← Kernel.sieve_eq i all, kept, sameRows_eq h]
  have found : Rows.Active 38 u t (sideRows true (sideRows false .nil xs) xs) := by
    exact activate (c:=short) (i:=i) (u:=u) (by decide) eqRows (live t ht).1 (live t ht).2
  rcases side_hit found with h|h
  · exact (side_hit h).resolve_left (by simp [Rows.Active])
  · exact h

def Roots (lo n : Nat) : Prop := ∀ i, lo ≤ i → i < lo+n → Root i

theorem single {i : Nat} (h : Root i) : Roots i 1 := by
  intro j lo hi
  rwa [show j = i by omega]

theorem append {i n m : Nat} (a : Roots i n) (b : Roots (i+n) m) : Roots i (n+m) := by
  intro j lo hi
  by_cases lt : j < i+n
  · exact a j lo lt
  · exact b j (by omega) (by omega)

theorem covered (roots : Roots 0 2187) : Covered short shortTable := by
  intro x hx ts hz nd many pass
  obtain ⟨p,hp,z,hx⟩ := label_exists short.k x hx
  change p < 177147 at hp
  let i := z % 2187
  let u := z / 2187
  have xe : Cong (3^57) x ((1+3^(short.k+1)*(i+short.roots*u))*4^p) := by
    change Cong (3^57) x ((1+3^(short.k+1)*(z%2187+2187*(z/2187)))*4^p)
    rwa [Nat.mod_add_div]
  have cl : Cluster (ts.map (p+·)) 125000 3 := by
    refine ⟨offsets_size nd, by rw [List.length_map]; exact many, ?_⟩
    intro a ha b hb
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    have : t ≤ 125000 := (pass t ht).1
    omega
  have live : ∀ v ∈ ts.map (p+·), v < 302147 ∧
      good 57 ((1+3^(short.k+1)*(i+short.roots*u))*4^v) = true := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    obtain ⟨bound,g⟩ := pass t ht
    change t ≤ 125000 at bound
    refine ⟨by omega,?_⟩
    rw [Nat.pow_add 4 p t, ← Nat.mul_assoc _ (4^p) (4^t),
      ← good_congr (Cong.mul xe (show Cong (3^57) (4^t) (4^t) from rfl))]
    exact g
  obtain ⟨zs,done,inside⟩ :=
    roots i (Nat.zero_le _) (Nat.mod_lt z (by decide)) u _ cl live
  let z' := i+2187*(u%3^6)
  let r := u/3^6*729
  have adjusted : Cong (3^57) x ((1+3^(short.k+1)*(z'+short.roots*r))*4^p) := by
    rwa [show z'+short.roots*r = i+short.roots*u by
      change i+2187*(u%729)+2187*(u/729*729) = i+2187*u
      omega]
  have eq : r%3^38 = (u/3^6%3^32)*729 := by
    unfold r
    rw [show (3:Nat)^38=3^32*729 by decide,Nat.mul_mod_mul_right]
  rw [← eq] at done
  exact leaf_sound (c:=short) (by decide) hp adjusted hz nd many (fun t ht => (pass t ht).1)
    (fun t ht => inside _ (List.mem_map.mpr ⟨t,ht,rfl⟩)) done

theorem series (h : Roots 0 2187) : ExactSeries 125000 4 57 shortPages :=
  short_chain.sound (extract (covered h))

end LocalBounds.Wide.Mid
