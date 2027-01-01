import SK252End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open OAI.NumberTheory.Transcendence.Tensor
open Gauss

/-- When all sites coincide the complete tuple of indices can
be read at that one site, even for a polynomial mixing the inputs. -/
theorem fold255 {F X ν : Type} [Field F] {L : PriceModel}
    (T : Trial F ν X) (a : Plane) (ht : ∀ i, T.site i = a)
    (M : Leg L X) (W : X → T.gears.idx → MvPolynomial (Option ν) F)
    (e : MvPolynomial (Option ν) F →+* L.K)
    (hm : ∀ k, (fun x => e (W x k)) ∈ M.space) :
    (deform197 T W).mapCoeff e ∈ (M.atSite a).lower := by
  obtain ⟨I,f,hf⟩ := M.exists_gen
  rw [hf.atSite a]
  have hs := hf.sim a (g := fun k x => e (W x k)) hm
  refine hs.trans ?_
  refine Fam.sim_pull (fun j => j) ?_ (fun _ _ => rfl)
  intro s i j hij h
  exact funext fun k => hij k (h.trans (ht k).symm)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fold255
