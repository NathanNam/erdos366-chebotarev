import SK228End
import SK262Advice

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


open WindowPrice
open scoped BigOperators
variable (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
omit [IsGalois ℚ E]
set_option maxHeartbeats 9000000


theorem post266 {ι X Y B : Type} {u : Ultrafilter ι} (L : Series u)
    [Finite X] [Nonempty X] (A : Env X) (t : ℝ) (f : X → Y) (h : Y → B) :
    (Read.tap (up t) (fun _ x => h (f x)) : Read L (fun _ => A)) ≤
    Read.tap (up t) (fun _ => f) := by
  refine Read.le_iff.mpr fun W z hz => ?_
  rw [World.sees_tap] at hz ⊢
  exact ⟨hz.1,hz.2.of_factors (.of_forall fun _ _ _ he => congrArg h he)⟩

def out266 (z : (p.pkt a c).Ω) (b : Fin (batch G)) := (p.pkt a c).value b z

theorem typed266 : (p.pkt a c).env.Typed p.out (out266 d p a c) := by
  intro x y h
  funext b
  exact (p.pkt a c).typed b h

variable {Q : Type}
def tap266 (q : (Fin (batch G) → 𝓞 E) → Q) (code : Q → 𝓞 E) :
    Tap E (p.pkt a c).env :=
  ⟨.full p.out,fun z => code (q (out266 d p a c z)),
    (typed266 d p a c).post (fun y => code (q y)),0⟩

def paid266 (q : (Fin (batch G) → 𝓞 E) → Q) (code : Q → 𝓞 E) :
    Test E (p.pkt a c).env :=
  tapped d p a c + pieceMarkers228 d p a c +
    Test.tap (tap266 d p a c q code) ((G:ℝ)^250)

theorem cap266 (E : Type) [Field E] [NumberField E] (m b : ℕ) [NeZero m] :
    Real.log (Nat.card (Fin b → ModO E m)) = b * (Module.finrank ℚ E : ℝ) * Real.log m := by
  rw [Nat.card_fun, ModO.card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,mul_assoc]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.post266
#print axioms Erdos366.Skeleton.Neutral.out266
#print axioms Erdos366.Skeleton.Neutral.typed266
#print axioms Erdos366.Skeleton.Neutral.tap266
#print axioms Erdos366.Skeleton.Neutral.paid266
#print axioms Erdos366.Skeleton.Neutral.cap266
