import SK1631End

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


open Erdos366.QuotientTerm Global366.GainLink.Packet
open scoped BigOperators
omit [IsGalois ℚ E]
variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥d.positiveMass → Labels E L)

open scoped NumberField
set_option maxHeartbeats 790000
set_option maxRecDepth 15000

def shiftAt1632 (p : Plan d G) (T ε : ℝ) (I : Type) [Fintype I] : Prop :=
    ∀ (i : I → Alphabet d) (l : ℕ), l ≤ 2*G^40 →
      ∀ x θ : ℝ, |x| ≤ T → 0 ≤ θ → θ ≤ T →
        let u := restrictTo d p i
        |increment (shiftObs187 u x) sys pr l (1 : Matrix I I (𝓞 E)) (fun _ => θ) -
          θ * shiftSlope187 u pr l (reserves245 d i).card (reserveDepth d p₀ G)| ≤ ε

theorem subsets1632 (hp : splitSequence E pr p₀) (hc : 0 < cap)
    (rep : Erdos366.PacketCosts.Represents sys Z) (hC : 1 ≤ C) (K : ℝ)
    (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
      sharpRun1552 d sys p₀ pr cap Z C shape current K r →
      ∀ t : List (Move1493Wide d G cap), t.length < G → ∀ j : Fin (G^2),
      let p := (schedule1530 d sys p₀ pr cap Z C shape current r t j).p
      ∀ S : Finset (Alphabet d), S.Nonempty → shiftAt1632 d sys p₀ pr p T ε S := by
  let ok := fun (S : Finset (Alphabet d)) (G : ℕ) => S.Nonempty →
    ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G),
      sharpRun1552 d sys p₀ pr cap Z C shape current K r →
      ∀ t : List (Move1493Wide d G cap), t.length < G → ∀ j : Fin (G^2),
        shiftAt1632 d sys p₀ pr (schedule1530 d sys p₀ pr cap Z C shape current r t j).p T ε S
  have per (S : Finset (Alphabet d)) : ∀ᶠ G : ℕ in atTop, ok S G := by
    by_cases hS : S.Nonempty
    · have : Nonempty S := hS.to_subtype
      filter_upwards [uniformShift1631 d sys p₀ pr cap Z C shape current hp hc rep hC K
        (I:=S) T he] with G estimate
      exact fun _ => estimate
    · exact .of_forall fun _ h => (hS h).elim
  filter_upwards [Filter.eventually_all.mpr per] with G good r hr t ht j p S hS
  exact good S hS r hr t ht j

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shiftAt1632
#print axioms Erdos366.Skeleton.Neutral.subsets1632
