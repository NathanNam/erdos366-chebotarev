import N64Copies
import N64AlgLength

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option Elab.async false
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {r s t : Type}
variable {p : Nat.Primes} {z : Tilt p} {n : ℕ}
variable (B : Coeff u ((prism p).A) X) {F : BProbe L I X}
variable {U W : Submodule (Trunc p z n) (r → (Trunc p z n))}

def red (p : Nat.Primes) (z : Tilt p) (n : ℕ) (r : Type) :
    (r → (prism p).A) →ₗ[(prism p).A] (r → Trunc p z n) :=
  { toFun := fun w j => Ideal.Quotient.mk _ (w j)
    map_add' := by intros; ext; simp
    map_smul' := by
      intro a w
      funext j
      exact map_smul (cutIdeal p (bracket p z) n).mkQ a (w j) }

theorem red_onto : Function.Surjective (red p z n r) := by
  intro w
  choose f hf using fun j => Ideal.Quotient.mk_surjective (w j)
  exact ⟨f,funext hf⟩

def liftU (U : Submodule (Trunc p z n) (r → (Trunc p z n))) : Submodule ((prism p).A) (r → ((prism p).A)) :=
  (U.restrictScalars ((prism p).A)).comap (red p z n r)

theorem lift_iff (w : r → ((prism p).A)) : w ∈ liftU U ↔ red p z n r w ∈ U := Iff.rfl

theorem lift_mono (h : U ≤ W) : liftU U ≤ liftU W :=
  fun w hw => h (show red p z n r w ∈ U from hw)

theorem lift_sup : liftU (U ⊔ W) = liftU U ⊔ liftU W := by
  refine le_antisymm ?_ (sup_le (lift_mono le_sup_left) (lift_mono le_sup_right))
  intro w hw
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp (show red p z n r w ∈ U ⊔ W from hw)
  obtain ⟨v,hv⟩ := red_onto a
  refine Submodule.mem_sup.mpr ⟨v,(lift_iff (U := U) v).mpr (hv.symm ▸ ha),w-v,?_,by abel⟩
  rw [lift_iff,map_sub,hv,← hab,add_sub_cancel_left]
  exact hb

def quotientMap (U : Submodule (Trunc p z n) (r → (Trunc p z n))) :
    let _ := Module.compHom ((r → (Trunc p z n)) ⧸ U) (algebraMap ((prism p).A) (Trunc p z n))
    (r → ((prism p).A)) →ₗ[((prism p).A)] ((r → (Trunc p z n)) ⧸ U) :=
  { toFun := fun w => U.mkQ (red p z n r w)
    map_add' := by intros; rw [map_add,map_add]
    map_smul' := by
      intro a w
      rw [map_smul,← IsScalarTower.algebraMap_smul (Trunc p z n) a,map_smul]
      rfl }

theorem quotientMap_onto : Function.Surjective (quotientMap U) :=
  by
    intro y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective y
    obtain ⟨w,rfl⟩ := red_onto x
    exact ⟨w,rfl⟩

theorem quotientMap_ker :
    let _ := Module.compHom ((r → (Trunc p z n)) ⧸ U) (algebraMap ((prism p).A) (Trunc p z n))
    LinearMap.ker (quotientMap U) = liftU U := by
  apply Submodule.ext
  intro w
  rw [LinearMap.mem_ker,lift_iff]
  exact Submodule.Quotient.mk_eq_zero U

end
end Erdos366.Drop
