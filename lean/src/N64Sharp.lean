import N64Cost
import N64Reduce

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {r s t : Type} [Fintype r] [Fintype s] [Fintype t]
variable {p : Nat.Primes} {z : Tilt p} {n : ℕ}
variable (B : Coeff u (prism p).A X) {F : BProbe L I X}
variable {U W : Submodule (Trunc p z n) (r → (Trunc p z n))}

variable {B} {a : ℝ} (H : Model B F z n a)
include H

theorem floor_kills {Q : BProbe L I (V r X)} (hq : Q ≤ copies r F) :
    LinearMap.ker (red p z n r) ≤ killed B Q := by
  refine le_trans ?_ (reverse_kill B hq)
  intro w hw
  rw [LinearMap.mem_ker] at hw
  apply diagonal_kill
  exact fun j => H.trivial (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hw j))

theorem upper_bound (hu : U.FG) {Q : BProbe L I (V r X)}
    (hq : Q ≤ copies r F) (hk : liftU U ≤ killed B Q) :
    Q.cap ≤ dlength p z n ((r → (Trunc p z n)) ⧸ U) * a := by
  let _ := Module.compHom ((r → (Trunc p z n)) ⧸ U) (algebraMap (prism p).A (Trunc p z n))
  refine quotient_bound (P := BProbe L I (V r X)) (q := p)
    (fun P => P.cap) (killed B) (quotientMap U) Q (nu p z) a
    quotientMap_onto (reverse_kill B) ?_ ?_ (all_zero B) (quot_series H.ne hu)
  · rw [quotientMap_ker]
    exact hk
  · exact fun T ht => drop_step H T (ht.trans hq)

theorem lower_bound (hu : U.FG) :
    ∃ Q ≤ copies r F, liftU U ≤ killed B Q ∧
      dlength p z n ((r → (Trunc p z n)) ⧸ U) * a ≤ Q.cap := by
  let _ := Module.compHom U (algebraMap (prism p).A (Trunc p z n))
  let incl : U →ₗ[(prism p).A] (r → (Trunc p z n)) :=
    { toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro t w
        change (algebraMap (prism p).A (Trunc p z n) t) • w.val = t • w.val
        rw [IsScalarTower.algebraMap_smul] }
  obtain ⟨Q,hq,hk,hd⟩ := lift_chain (P := BProbe L I (V r X)) (q := p)
    (fun P => P.cap) (killed B) (red p z n r) (copies r F) (nu p z) a
    red_onto (reverse_kill B) (floor_kills H le_rfl) (drop_step H)
    (sub_series H.ne hu) incl
  refine ⟨Q,hq,?_,?_⟩
  · exact fun w hw => hk w ⟨⟨_,(lift_iff w).mp hw⟩,rfl⟩
  · rw [total_cap H,← length_split H.ne hu,add_mul] at hd
    linarith

theorem exists_kernel (hu : U.FG) :
    ∃ Q : BProbe L I (V r X), Q.cap = dlength p z n ((r → (Trunc p z n)) ⧸ U) * a ∧
      ∀ P, P ≤ Q ↔ P ≤ copies r F ∧ liftU U ≤ killed B P := by
  obtain ⟨Q,hq,hk,hd⟩ := lower_bound H hu
  refine ⟨Q,le_antisymm (upper_bound H hu hq hk) hd,fun P => ⟨fun h =>
    ⟨h.trans hq,hk.trans (reverse_kill B h)⟩,?_⟩⟩
  rintro ⟨hp,hl⟩
  have he := upper_bound H hu (sup_le hq hp) (by rw [kill_sup]; exact le_inf hk hl)
  have eq : Q = Q ⊔ P := BProbe.eq_of_cap_le le_sup_left (he.trans hd)
  exact le_trans le_sup_right eq.ge

end
end Erdos366.Drop
