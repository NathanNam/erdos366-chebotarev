import KernelClose

namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def exceptions : List ℕ := [
  86096847085670000196084962450078322, 47116128896261596331524418282573,
  1262403975253755261, 690845140450082, 18,
  229215739846909398233742135630654259, 1176919927520329404220, 6042955,
  2639672271228477709445165161267490169197303228, 62601762954110478052261782187936011,
  88916, 9494342272670, 157224910564091467091392,
  9016525984571059012986785458052917358613729, 726330579156282480117537546, 228594845490]

def item (D H p q : ℕ) : Bool :=
  let A := p^2
  let B := D*q^2
  decide (0<p ∧ 0<q ∧ (A-B+(B-A))^2*(H^2+3)<D*A ∧ Nat.gcd p q=1 ∧
    (A+3≠B ∨ q%2=1 ∨ p/2 ∈ exceptions))

theorem item_sound {D H p q x y : ℕ} (hx : 0<x) (hy : 0<y) (even : y%2=0)
    (eq : x^2+3=D*y^2) (hi : x ≤ H) (good : item D H p q=true)
    (lo : 3*q<x) : x/2 ∈ exceptions := by
  simp only [item,decide_eq_true_eq] at good
  obtain ⟨hp,hq,h,hg,he⟩ := good
  have hd : 0<D := by by_contra! hz; rw [show D=0 by omega,zero_mul] at eq; omega
  have s : (((p:ℤ)^2-(D:ℤ)*q^2)^2)*((H:ℤ)^2+3)<(D:ℤ)*p^2 := by
    have a : ((↑(p^2-D*q^2)+↑(D*q^2-p^2)):ℤ)^2=((p:ℤ)^2-(D:ℤ)*q^2)^2 := by
      rcases le_total (p^2) (D*q^2) with h1|h1
      · rw [Nat.sub_eq_zero_of_le h1,Int.natCast_sub h1]
        push_cast
        ring
      · rw [Nat.sub_eq_zero_of_le h1,Int.natCast_sub h1]
        push_cast
        ring
    rw [← a]
    exact_mod_cast h
  have e : p*y=x*q := by
    have := linear (D:=(D:ℤ)) (p:=(p:ℤ)) (q:=(q:ℤ)) (x:=(x:ℤ))
      (H:=(H:ℤ)) (y:=(y:ℤ)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by exact_mod_cast eq) (by omega) s
    exact_mod_cast this
  obtain ⟨rfl,rfl⟩ := primitive hy hq eq hg e
  exact (he.resolve_left (not_not.mpr eq)).resolve_left (by omega)

end Kernel366
#print axioms Kernel366.item_sound
