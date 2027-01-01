import SK187Chosen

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open WindowPrice
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

open Global366.GainLink Global366.GainLink.Packet Global366.RealLocal

/-- Use an existing environment for an unused initial index. This
carries no claim about any positive-stage prices or geometry. -/
def blank187 {G₀ : ℕ} (p : Plan d G₀) : Plan d G where
  A := p.A
  many := p.many
  out := p.out
  tag := p.tag
  pkt := fun i c => {
    Ω := (p.pkt i c).Ω
    env := (p.pkt i c).env
    leaf := fun _ _ _ => 0
    ht := fun _ _ _ _ _ => rfl
    value := fun _ _ => 0
    typed := fun _ _ _ _ => rfl
    taps := (p.pkt i c).taps
    only := (p.pkt i c).only }
  mix := p.mix
  unimodular := p.unimodular
  width := p.width
  reserveWidth := p.reserveWidth
  floor := p.floor
  κ₀ := p.κ₀
  pos := p.pos
  current := p.current
  old := p.old

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (q : ∀ G : ℕ, Fin (G^2) → Plan d G)

/-- Selection produces one sequence, common to all test depths and
tolerances, including a harmless fill at G=0 where there is no candidate. -/
theorem plan187 (hc : 0 < cap)
    (hu : candidateUpper d sys p₀ pr cap (fun G j => XZ d (q G j)))
    (hl : candidateLoss d sys p₀ pr cap (fun G j => XZ d (q G j))) :
    ∃ a : ∀ G : ℕ, Plan d G, (∀ G, 0 < G → ∃ j, a G = q G j) ∧
      costClause d sys p₀ pr cap (fun G => XZ d (a G)) := by
  obtain ⟨f,hf⟩ := chosen187 d sys p₀ pr cap _ hc hu hl
  let a := fun G => if hg : 0 < G then q G (f G hg) else
    blank187 d (q 1 ⟨0,by decide⟩)
  have ha (G : ℕ) (hg : 0 < G) : a G = q G (f G hg) := by
    simp only [a,dite_eq_left hg]
  refine ⟨a,fun G hg => ⟨_,ha G hg⟩,fun ε he => ?_⟩
  filter_upwards [eventually_gt_atTop 0,hf ε he] with G hg h
  rw [ha G hg]
  exact h hg

/-- The original joint form follows when the common properties hold
for selections from this same family. No prime or packet system is
reselected after optimizing the costs. -/
theorem toBasis187
    (h : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Imaginary K →
      ∀ x y : K, Nonrational x y → ∀ n : ℕ, 0 < n → Even n →
      ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
        (D : Presentation x y P S L n), D.Regular →
      ∀ (Q : Finset Nat.Primes) (c : ℝ), 0 < c →
      ∃ s : WindowPrice.System K, paired s ∧
      ∃ (p : ℕ → ℕ) (f : ∀ G : ℕ, Fin (G^2) → Plan D G), splitSequence K Q p ∧
      (∀ a : ∀ G : ℕ, Plan D G, (∀ G, 0 < G → ∃ j, a G = f G j) → common D s Q a) ∧
      candidateUpper D s p Q c (fun G j => XZ D (f G j)) ∧
      candidateLoss D s p Q c (fun G j => XZ D (f G j))) :
    basis721 := by
  intro K _ _ _ hi x y hx n hn he P S L _ _ _ D hd Q c hc
  obtain ⟨s,hs,p,f,hp,hcom,hu,hl⟩ := h K hi x y hx n hn he P S L D hd Q c hc
  obtain ⟨a,ha,ht⟩ := plan187 D s p Q c f hc hu hl
  exact ⟨s,hs,p,a,hp,hcom a ha,ht⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.blank187
#print axioms Erdos366.Skeleton.Neutral.plan187
#print axioms Erdos366.Skeleton.Neutral.toBasis187
