import SK1631End
import SK1615Choice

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

theorem zero1634 {I : Type} [Fintype I] (r : Readings E I G) :
    shiftObs187 r 0 = r := by
  simp [shiftObs187]

theorem actual1634 (hp : splitSequence E pr p₀) (hc : 0 < cap) (rep : Erdos366.PacketCosts.Represents sys Z)
    (hC : 1 ≤ C) (K : ℝ)
    (q : ∀ G : ℕ, Fin (G^2) → Plan d G)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1530 d sys p₀ pr cap Z C shape current G)
       (t : List (Move1493Wide d G cap)), sharpRun1552 d sys p₀ pr cap Z C shape current K r ∧
        t.length < G ∧ ∀ j, q G j = (schedule1530 d sys p₀ pr cap Z C shape current r t j).p)
    {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ (j : Fin (G^2)) (i : I → Alphabet d) (l : ℕ), l ≤ 2*G^40 →
      ∀ x θ : ℝ, |x| ≤ T → 0 ≤ θ → θ ≤ T →
        let u := restrictTo d (q G j) i
        |increment (shiftObs187 u x) sys pr l (1 : Matrix I I (𝓞 E)) (fun _ => θ) -
          θ * shiftSlope187 u pr l (reserves245 d i).card (reserveDepth d p₀ G)| ≤ ε := by
  filter_upwards [live,uniformShift1631 d sys p₀ pr cap Z C shape current hp hc rep hC K
    (I:=I) T he] with G hl hu j i l hn x θ hx ht hb
  obtain ⟨r,t,hr,h,eq⟩ := hl
  rw [eq j]
  intro u
  rw [← identEq1615 E I]
  exact hu r hr t h j i l hn x θ hx ht hb

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.zero1634
#print axioms Erdos366.Skeleton.Neutral.actual1634
