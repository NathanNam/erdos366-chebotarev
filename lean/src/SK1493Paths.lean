import SK1493Walk
import SK1493Change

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

structure Move1493 (G : ℕ) (cap : ℝ) where
  j : Fin (G^2)
  M : Rows d
  h : Fin (Count d) → ℝ
  basis : Function.Bijective M.mulVec
  size : boundedEntries M (Real.exp ((G:ℝ)^2))
  order : Antitone h
  range : ∀ i, 0 ≤ h i ∧ h i ≤ cap

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ)

abbrev Offers1493 (G : ℕ) :=
  List (Move1493 d G cap) → Fin (G^2) → Factors1493 d pr G

variable (Q : Offers1493 d pr cap G)

def pathValue1493 (root : ℝ) : List (Move1493 d G cap) → ℝ
  | [] => root
  | i :: s => score1493 d sys p₀ pr (Q s i.j) i.M i.h

def chain1493 (lo hi e : ℝ) : Prop :=
  (∀ s, List.length s = G → pathValue1493 d sys p₀ pr cap Q lo s ≤ hi) ∧
  ∀ s, List.length s < G → ∀ j,
    pathValue1493 d sys p₀ pr cap Q lo s ≤ basal1493 d sys p₀ pr (Q s j) + e

omit [IsGalois ℚ E] in
theorem selectLevel1493 (hg : 0 < G) {lo hi e : ℝ}
    (hc : chain1493 d sys p₀ pr cap Q lo hi e) :
    ∃ s : List (Move1493 d G cap), s.length < G ∧
      ∀ j (M : Rows d), Function.Bijective M.mulVec →
      boundedEntries M (Real.exp ((G:ℝ)^2)) →
      ∀ h : Fin (Count d) → ℝ, Antitone h → (∀ i, 0 ≤ h i ∧ h i ≤ cap) →
        discrepancy d (XZ d (Q s j).p) sys p₀ pr M h ≤ (hi-lo)/G + e := by
  obtain ⟨s,hs,ht⟩ := halt1493 (pathValue1493 d sys p₀ pr cap Q lo)
    (fun s i => basal1493 d sys p₀ pr (Q s i.j)) G hg lo hi e le_rfl
    hc.1 (fun s h i => hc.2 s h i.j)
  refine ⟨s,hs,?_⟩
  intro j M hm hb h ho hr
  rw [difference1493 d sys p₀ pr (Q s j) M h hm (fun i => (hr i).1),sub_le_iff_le_add,add_comm ((hi-lo)/(G:ℝ) + e)]
  exact ht ⟨j,M,h,hm,hb,ho,hr⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Move1493
#print axioms Erdos366.Skeleton.Neutral.Offers1493
#print axioms Erdos366.Skeleton.Neutral.pathValue1493
#print axioms Erdos366.Skeleton.Neutral.chain1493
#print axioms Erdos366.Skeleton.Neutral.selectLevel1493
