import SK231Total
import SK231Psi
import SK231Decay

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
variable (p : Plan d G)

omit [IsGalois ℚ E] in
/-- The reserve contains none of the current markers. Its entire
scaled charge is negligible at each fixed place. -/
theorem rapid231 (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) (v : FinPlace E)
    (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, heat230 d (q G) (C := Current d)
      (fun x => Sum.inr (Sum.inr x)) v ≤ tiny m G := by
  obtain ⟨B,k,hB,ho⟩ := hg.1
  obtain ⟨R,hR,hψ⟩ := psi231 d B hB
  filter_upwards [ho,hg.2.2 0,decay231 B R (2*Fintype.card (Current d)/v.place.weight) m]
    with G h hs hlim
  have ht (l : L) : ((q G).tag l).mass ≤ 2*(q G).out.mass := by
    apply (div_le_iff₀ (q G).out.mass_pos).mp
    have hratio := (abs_le.mp (hs l).1).2
    rw [tiny,pow_zero,div_one] at hratio
    linarith only [hratio]
  exact (total231 d (q G) hB hR h.2.1 h.2.2.2.1 ht hψ v).trans hlim

omit [IsGalois ℚ E] in
theorem allHeat231 (q : ∀ G : ℕ, Plan d G) (hg : geometry d q)
    (pr : Finset Nat.Primes) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ b ∈ pr, ∀ v : PPlace E b.val,
      heat230 d (q G) (C := Current d) (fun x => Sum.inr (Sum.inr x)) v.val ≤ tiny m G :=
  (eventually_all_finset _).mpr fun _ _ =>
    eventually_all.mpr fun v => rapid231 d q hg v.val m


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rapid231
#print axioms Erdos366.Skeleton.Neutral.allHeat231
