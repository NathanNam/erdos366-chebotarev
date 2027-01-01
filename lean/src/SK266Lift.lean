import SK266Code
import SK266Supply
import SK266Raise
import SK266Kernel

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

variable (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
    {Q : Type} [AddCommGroup Q] [Finite Q]
    (q : (Fin (batch G) → 𝓞 E) → Q) (code : Q → 𝓞 E)
    (f : Q →+ (Fin (batch G) → ModO E (modulus pr l)))

include f in
/-- The price lost when the full quotient is replaced by the
coordinate prefixes at the ceiling and literal outputs below. -/
theorem lift266 (hf : Function.Surjective f)
    (hq : ∀ x b, f (q x) b = modO (modulus pr l) (x b))
    {t : ℝ} (ht : t ≤ (G:ℝ)^250) :
    sys.C.cost (paid266 d p a c q code) ≤ sys.C.cost (piece228 d p pr l t a c) +
      p.out.mass * ((G:ℝ)^250 - t) *
        (Real.log (Nat.card Q) - (batch G:ℝ) * Module.finrank ℚ E * Real.log (modulus pr l)) := by
  let : NeZero (modulus pr l) := ⟨(modulusPositive pr l).ne'⟩
  obtain ⟨h,hi,hcard⟩ := fibers266 f hf
  rw [cap266 E] at hcard
  rw [← hcard]
  apply sys.C_transfer.cost_le_of_ub
  intro Z
  let A := (p.pkt a c).env
  let T := (G:ℝ)^250
  let g := fun x => q (out266 d p a c x)
  let base := (tapped d p a c + pieceMarkers228 d p a c).read Z
  have hr := raise266 Z.series g ((typed266 d p a c).post q) f h hi ht
  refine (hr.sup_left base).mono ?_ ?_
  · rw [paid266,Test.read_add,Test.read_tap]
    exact sup_le_sup le_rfl ((Tap.read_le_tap Z _ _).trans
      (post266 Z.series A T g code))
  · rw [piece228,piecePrior228,Test.read_add,Test.read_add]
    have hl := (post266 Z.series A t (out266 d p a c) q).trans (exact266 d p a c Z t)
    have he : (fun x => f (g x)) =
        (fun x b => modO (modulus pr l) ((p.pkt a c).value b x)) :=
      funext fun x => funext (hq (out266 d p a c x))
    refine sup_le (le_sup_left.trans le_sup_left) (sup_le (hl.trans le_sup_right) ?_)
    have hh : ∀ x, f (g x) = (fun b => modO (modulus pr l) ((p.pkt a c).value b x)) :=
      congrFun he
    simp only [hh]
    exact (prefix266 d p a c Z (modulus pr l) T).trans (le_sup_right.trans le_sup_left)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lift266
