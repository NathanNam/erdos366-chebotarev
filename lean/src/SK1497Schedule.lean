import SK1497Rotation
import SK1497Arrays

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
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) {v : FinPlace E} (lab : ScaledModel v 0) (C : ℝ) (D m s k : ℕ)
    {W : ℝ}

abbrev Schedule1497 (G : ℕ) (W : ℝ) :=
  ∀ t : List (Move1493 d G cap), Fin (G^2) → Array1497 d p₀ t W

variable (A : Schedule1497 d p₀ cap G W)

def offers1497 : Offers1493 d pr cap G :=
  fun t j => asFactors1497 d p₀ pr t (A t j)

def terminal1497 (B R e : ℝ) : Prop :=
  (∀ j, bands1497 d p₀ pr [] (A [] j) sys (reserveRows187 d) 0 B R e) ∧
    ∀ (i : Move1493 d G cap) t, (i::t).length = G →
      bands1497 d p₀ pr t (A t i.j) sys i.M i.h B R e

def stepBills1497 : Prop :=
  ∀ (i : Move1493 d G cap) (t : List (Move1493 d G cap)),
    (i::t).length < G → ∀ j : Fin (G^2),
    priced1495 d sys pr (asFactors1497 d p₀ pr t (A t i.j))
      (asFactors1497 d p₀ pr (i::t) (A (i::t) j)) i.M i.h lab C D m s k

omit [IsGalois ℚ E] in
theorem endpoints1497 {B R e : ℝ} (hg : 0 < G) (hp : 0 < cap)
    (h : terminal1497 d sys p₀ pr cap A B R e) :
    ends1493 d sys p₀ pr cap (offers1497 d p₀ pr cap A) cap B R e :=
  ⟨fun j => liftBands1497 d p₀ pr [] (A [] j) sys _ 0 hg hp (fun _ => ⟨le_rfl,hp.le⟩) (h.1 j),
   fun i t ht => liftBands1497 d p₀ pr t (A t i.j) sys _ _ hg hp i.range (h.2 i t ht)⟩

omit [IsGalois ℚ E] in
theorem installations1497
    (h : stepBills1497 d sys p₀ pr cap lab C D m s k A) :
    fit1495 d sys p₀ pr cap lab C D m s k (offers1497 d p₀ pr cap A) := by
  intro i t ht j
  exact ⟨stepRotation1497 d p₀ pr t i ht (A t i.j) (A (i::t) j),h i t ht j⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Schedule1497
#print axioms Erdos366.Skeleton.Neutral.offers1497
#print axioms Erdos366.Skeleton.Neutral.terminal1497
#print axioms Erdos366.Skeleton.Neutral.stepBills1497
#print axioms Erdos366.Skeleton.Neutral.endpoints1497
#print axioms Erdos366.Skeleton.Neutral.installations1497
