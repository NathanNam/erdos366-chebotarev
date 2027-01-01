import SK1497Past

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

variable (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) {cap : ℝ}
  (t : List (Move1493 d G cap))

def zone1497 : Finset (Alphabet d) :=
  Finset.univ.map (⟨fun c : Current d => Sum.inr (Sum.inr c),
    fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩ : Current d ↪ Alphabet d)

omit [IsGalois ℚ E] in
theorem size1497 : (zone1497 d).card = Fintype.card (Current d) := by
  rw [zone1497,Finset.card_map,Finset.card_univ]

def levels1497 (i : Fin (G-1)) : Alphabet d → ℝ :=
  past1497 0 (fun x : Move1493 d G cap => x.h ∘ (reserveOrder187 d).symm) t i.val

def prices1497 (i : Fin (G-1)) : Alphabet d → ℝ :=
  past1497 (untouched1493 (G:=G) d p₀)
    (fun x : Move1493 d G cap => selectedWidth187 d p₀ G x.M ∘ (reserveOrder187 d).symm) t i.val

omit [IsGalois ℚ E] in
theorem levelsRange1497 (hp : 0 < cap) (i : Fin (G-1)) (j : Alphabet d) :
    0 ≤ levels1497 d t i j ∧ levels1497 d t i j ≤ cap := by
  unfold levels1497
  rcases pastCases1497 (0 : Alphabet d → ℝ)
    (fun x : Move1493 d G cap => x.h ∘ (reserveOrder187 d).symm) t i.val with h | ⟨x,h⟩
  · rw [h]
    exact ⟨le_rfl,hp.le⟩
  · rw [h]
    exact x.range _

omit [IsGalois ℚ E] in
theorem pricesSum1497 (i : Fin (G-1)) :
    ∑ j, prices1497 d p₀ t i j =
      -(Module.finrank ℚ E : ℝ) * reserveDepth d p₀ G * (zone1497 d).card := by
  rw [size1497]
  unfold prices1497
  rcases pastCases1497 (untouched1493 (G:=G) d p₀)
    (fun x : Move1493 d G cap => selectedWidth187 d p₀ G x.M ∘ (reserveOrder187 d).symm) t i.val
      with h | ⟨x,h⟩
  · rw [h,← sumUntouched1493]
    exact fixed212 d p₀ G _ (reserveBij187 d)
  · rw [h]
    exact ((reserveOrder187 d).symm.sum_comp
      (selectedWidth187 d p₀ G x.M)).trans (fixed212 d p₀ G x.M x.basis)

structure Array1497 (W : ℝ) where
  p : Plan d G
  word : Fin p.A ≃ (Fin (G-1) → Alphabet d)
  width : ∀ a, p.width a = W + ∑ i, if word a i ∈ zone1497 d then -reserveDepth d p₀ G else 0
  top : ∀ a, p.floor a = (G:ℝ)^6 + ∑ i, levels1497 d t i (word a i)

variable {W : ℝ}

def asFactors1497 (a : Array1497 d p₀ t W) : Factors1493 d pr G where
  p := a.p
  width l := commonWidth187 E pr l a.word W (prices1497 d p₀ t)
  total l := factorFee187 (XZ d a.p) pr l a.word W (reserveDepth d p₀ G)
    (zone1497 d) _ a.width (pricesSum1497 d p₀ t)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.zone1497
#print axioms Erdos366.Skeleton.Neutral.size1497
#print axioms Erdos366.Skeleton.Neutral.levels1497
#print axioms Erdos366.Skeleton.Neutral.prices1497
#print axioms Erdos366.Skeleton.Neutral.levelsRange1497
#print axioms Erdos366.Skeleton.Neutral.pricesSum1497
#print axioms Erdos366.Skeleton.Neutral.Array1497
#print axioms Erdos366.Skeleton.Neutral.asFactors1497
