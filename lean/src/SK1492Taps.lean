import SK1492Goals
import SK1492Moduli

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


open scoped BigOperators
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}

variable [Finite X] [Nonempty X] {v : FinPlace K} {κ : ℝ}

def short1492 (a : List (Tap1162 A)) (L : ScaledModel v κ) (g : Factor) :=
  (a.map fun t => ((Probe.mask (I := t.c.I) (X := fun _ => t.Y)
      t.c.J 0 (up (max 0 (g.val*t.h)))).read (fun _ => t.f) :
      Read L.series (fun _ => A))).toFinset.sup id

def long1492 (a : List (Tap K A × ℝ)) (L : ScaledModel v κ) (g : Factor) :=
  (a.map fun t => ((Probe.mask (I := t.1.cut.I)
      (X := fun j => Fin (Module.finrank ℤ (𝓞 K)) → ZMod (SectorTap.seq L.U j))
      t.1.cut.J 0 (up (max 0 (g.val*t.2)))).read
      (fun _j x i => (coords1492 t.1 x i : ZMod (SectorTap.seq L.U _j))) :
      Read L.series (fun _ => A))).toFinset.sup id

theorem splitTaps1492 (B : Test K A) (h : B.Taps) :
    ∃ (a : List (Tap1162 A)) (b : List (Tap K A × ℝ)),
      ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (g : Factor),
        (rescale1492 g B).read L = short1492 a L g ⊔ long1492 b L g := by
  induction B using Test.induct2 with
  | zero =>
    exact ⟨[],[],by intros; simp [short1492,long1492]⟩
  | win w I t => exact False.elim ((Test.all_win ..).mp h)
  | tap t r =>
    have Hr (g : Factor) : rescale1492 g (Test.tap t r) = Test.tap t (g.val*r) := rfl
    by_cases ht : t.m = 0
    · refine ⟨[],[(t,r)],?_⟩
      intro v κ L g
      rw [Hr,Test.read_tap,readExact1492 t L _ ht]
      simp [short1492,long1492]
    have : NeZero t.m := ⟨ht⟩
    let := Fintype.ofFinite (ModO K t.m)
    let z : Tap1162 A := {
      Y := ModO K t.m
      c := t.cut
      h := r
      f := fun x => modO t.m (t.x x)
      typed := t.typed.post (modO _) }
    refine ⟨[z],[],?_⟩
    intro v κ L g
    rw [Hr,Test.read_tap,readResidue1492 t L]
    simp [short1492,long1492,z]
  | add t u ih ik =>
    obtain ⟨a,b,ha⟩ := ih ((Test.all_add ..).mp h).1
    obtain ⟨c,d,hc⟩ := ik ((Test.all_add ..).mp h).2
    refine ⟨a++c,b++d,?_⟩
    intro v κ L g
    rw [map_add, Test.read_add,ha,hc]
    simp only [short1492,long1492,List.map_append,List.toFinset_append,sup_union]
    exact sup_sup_sup_comm ..

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.short1492
#print axioms Erdos366.Skeleton.Neutral.long1492
#print axioms Erdos366.Skeleton.Neutral.splitTaps1492
