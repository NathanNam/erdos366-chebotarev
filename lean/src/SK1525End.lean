import SK1524End
import SK1522End
import SK1514End
import DC12Final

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


open Erdos366.BatchGate Erdos366.SingleRuns Erdos366.Phases Erdos366.SplitDigits
open Erdos366.UniformStep (grain pad log_large)
open Erdos366.Skeleton.Prime
open Real
set_option maxHeartbeats 3900000

open Erdos366.GroupOrder Erdos366.Paths
open Global366.GainLink.Packet

variable (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ)

omit [IsGalois ℚ E] in
theorem auxiliary1525 (hp : splitSequence E pr p₀) :
    Auxiliary E (primes1514 pr) p₀ := by
  refine ⟨hp.1,?_⟩
  filter_upwards [hp.2] with G h
  refine ⟨h.1,?_,h.2.1⟩
  intro hm
  obtain ⟨p,hs,eq⟩ := Finset.mem_image.mp hm
  exact h.2.2 p hs eq.symm

theorem align1525 (intervals : PrincipalIntervals) (hi : Imaginary E) (hp : splitSequence E pr p₀) :
    ∃ (current : ↥d.positiveMass → Labels E L) (F : ℕ) (C₀ : ℝ),
      (∀ {m : ℕ} (p : Plan d m), p.current = current → currentBands d p) ∧
      0 < offset1518 d ∧ offset1518 d < span1518 d ∧ 1 ≤ C₀ ∧
      ∀ C : ℝ, C₀ ≤ C → ∀ᶠ G : ℕ in atTop,
      ∃ (B : Board L E G (symbols1518 d) (degree1522 E))
        (t : Fin (lengthOf B) → ℝ)
        (x₁ : Fin (lengthOf B) → Fin (symbols1518 d+1) → ℝ)
        (P₀ : Supply B) (p : ℕ),
        B.C = span1518 d ∧ Erdos366.CommonCuts.budget B.J B.P (degree1522 E) (symbols1518 d) = F ∧
        (∀ i s, ∀ r ∈ B.P i s, (r.leaf,r.aut) = i) ∧
        Caps B C ∧ distinct1511 B ∧
        translated1512 d B (letter1518 d) current (offset1518 d) ∧
        Erdos366.GroupOrder.Placed G B.J B.P B.R (degree1522 E) x₁ t ∧
        (∀ c, P₀.p c ∉ support1501 pr ∧ P₀.p c ≠ p₀ G ∧
          ∀ b, P₀.q c b ∉ support1501 pr ∧ P₀.q c b ≠ p₀ G) ∧
        B.R none = log p ∧ p.Prime ∧ p ∉ support1501 pr ∧ p ≠ p₀ G ∧
        Split E p ∧ Nonempty (PPlace E p) ∧
        (G:ℝ)^6 ≤ log p ∧ log p ≤ (G:ℝ)^6 + 1 + grain G := by
  obtain ⟨current,F,C₀,hcur,hθ,hspan,h₀,build⟩ := boards1522 d
  refine ⟨current,F,C₀,hcur,hθ,hspan,h₀,?_⟩
  intro C le
  have aux := auxiliary1525 pr p₀ hp
  have supplies := supply1524 intervals E hi (primes1514 pr)
    (fun q h => by obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h; exact p.property)
    p₀ aux (symbols1518 d) (degree1522 E) Fintype.card_pos _ (hθ.trans hspan).le
  have tile := Erdos366.GroupOrder.simultaneous (symbols1518 d) (degree1522 E) F
    Fintype.card_pos (hθ.trans hspan).le
  filter_upwards [supplies,tile] with G src grid
  obtain ⟨m,mp,mc,mb,install⟩ := grid
  obtain ⟨p,prime,supply⟩ := src m mp mc mb
  let R := fun i => log (p i)
  have near (i : Circles (symbols1518 d)) : |R i - pad G/100*m i| ≤ grain G := by
    obtain ⟨l,u⟩ := (prime i).1.2.2.2.2.2
    rw [abs_of_nonneg (sub_nonneg.mpr l)]
    exact sub_le_iff_le_add'.mpr u
  obtain ⟨good,schedule⟩ := install R near
  obtain ⟨B,cB,rB,budgetB,lab,caps,nd,htr⟩ := build C le G R good
  obtain ⟨P₀,ep,eq⟩ := supply B cB.le (by rw [rB]; intro i; rfl)
  have ok := B.ok
  rw [cB] at ok
  obtain ⟨x₁,t,pl⟩ := schedule B.J B.P B.nd B.all budgetB.le ok lab B.blank
  have off (p : ℕ) (h : p ∉ primes1514 pr) : p ∉ support1501 pr :=
    fun hh => h (Finset.mem_image.mpr hh)
  have h₁ := (prime none).1
  refine ⟨B,t,x₁,P₀,p none,cB,budgetB,lab,caps,nd,htr,?_,?_,?_,h₁.1,
    off _ h₁.2.1,h₁.2.2.1,h₁.2.2.2.1,(prime none).2,?_,?_⟩
  · rw [rB]
    exact pl
  · intro c
    have h := (prime (some c)).1
    rw [ep]
    exact ⟨off _ h.2.1,h.2.2.1,fun b => ⟨off _ (eq c b).1,(eq c b).2⟩⟩
  · rw [rB]
  · exact (mb none).1.trans h₁.2.2.2.2.2.1
  · exact h₁.2.2.2.2.2.2.trans (add_le_add (mb none).2 le_rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.auxiliary1525
#print axioms Erdos366.Skeleton.Neutral.align1525
