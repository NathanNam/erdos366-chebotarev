import SK1492Data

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


open WindowPrice ScaledModel ProbeCalculus
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000
variable {K X : Type} [Field K] [NumberField K] {A : Env X} (a : Tap K A)
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (h : ℝ)

def coords1492 (x : X) : Fin (Module.finrank ℤ (𝓞 K)) → ℤ :=
  (Module.finBasis ℤ (𝓞 K)).equivFun (a.x x)

theorem coordsTyped1492 : A.Typed a.cut.I (coords1492 a) :=
  a.typed.post (Module.finBasis ℤ (𝓞 K)).equivFun

variable [Finite X] [Nonempty X]

theorem tapClip1492 : a.read L h = a.read L (max 0 h) := by
  rcases le_total h 0 with hh|hh
  · rw [max_eq_left hh,Tap.read_bot L a hh,Tap.read_zero]
  rw [max_eq_right hh]

theorem readResidue1492 [NeZero a.m] :
    a.read L h =
      ((Probe.mask (I := a.cut.I) (X := fun _ => ModO K a.m)
        a.cut.J 0 (up (max 0 h))).read (fun _ x => modO a.m (a.x x)) :
        Read L.series (fun _ => A)) := by
  rw [tapClip1492]
  exact Read.tapMod_ne_zero _ _ _ _

theorem readExact1492 (hm : a.m = 0) :
    a.read L h =
      ((Probe.mask (I := a.cut.I)
        (X := fun j => Fin (Module.finrank ℤ (𝓞 K)) → ZMod (SectorTap.seq L.U j))
        a.cut.J 0 (up (max 0 h))).read
        (fun _j x i => (coords1492 a x i : ZMod (SectorTap.seq L.U _j))) :
        Read L.series (fun _ => A)) := by
  rw [tapClip1492,Tap.read,hm,Read.tapMod_exact]
  let b := Module.finBasis ℤ (𝓞 K)
  let φ := fun j => ModO.equiv b (SectorTap.seq L.U j)
  have he : (fun j x i => (coords1492 a x i : ZMod (SectorTap.seq L.U j))) =
      (fun j x => φ j (modO (SectorTap.seq L.U j) (a.x x))) := by
    funext j x i
    exact (ModO.equiv_modO b _ _ _).symm
  rw [he]
  refine Read.ext fun W z _ => ?_
  rw [World.sees_read (by exact .of_forall fun j => a.typed.post (modO _)),
    World.sees_read (by exact .of_forall fun j => a.typed.post (fun x => φ j (modO (SectorTap.seq L.U j) x)))]
  refine and_congr_right fun _ => ⟨fun hx => ?_,fun hx => ?_⟩
  · exact hx.mask_map a.cut.le (fun j => (φ j).toAddMonoidHom)
  exact World.has_mask_of_injective a.cut.le (fun j => (φ j).toAddMonoidHom)
    (.of_forall fun j => (φ j).injective) hx

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coords1492
#print axioms Erdos366.Skeleton.Neutral.coordsTyped1492
#print axioms Erdos366.Skeleton.Neutral.tapClip1492
#print axioms Erdos366.Skeleton.Neutral.readResidue1492
#print axioms Erdos366.Skeleton.Neutral.readExact1492
