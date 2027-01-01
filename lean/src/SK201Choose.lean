import SK201Sheet
import SK201Clear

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


open WindowPrice Erdos366.Skeleton.ShortRows
variable (b : Stage d)

/-- A local box enforces integrality off the exact union of the
original support and the bands, even when the block is scalar. -/
theorem sheetIntegral201 (hb : inputs d b) (h : Option S) (σ : Gal(E/ℚ))
    (s ρ : ℝ) (χ : Idx n h → E)
    (hr : ∀ p : Nat.Primes, ∀ v : PPlace E p.val, localRows d b.family d.mesh h σ s ρ p v χ)
    (v : FinPlace E) (hv : v.resPrime ∉ primes201 d b s ρ) (i : Idx n h) :
    v.abv (χ i) ≤ 1 := by
  let u : PPlace E v.resPrime.val := ⟨v,rfl⟩
  have hpr : v.resPrime ∉ b.pr := fun hm => hv (Finset.mem_union_left _ hm)
  have hw := (hb.2.2.2.2.2.2 v.resPrime hpr u).1
  have hnone : ¬∃ m, ShortRows.resonant d.mesh s ρ v.resPrime m := fun he =>
    hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr he))
  exact (hr v.resPrime u).2.2 (fun _ => by simp [ShortRows.weight,hw]) hnone i

theorem sheetAt201 (hb : inputs d b) (h : Option S) (σ : Gal(E/ℚ)) (η ρ : ℝ) (j : ℕ)
    (hh : atBand d b.family d.mesh h σ η ρ j) :
    ∃ R, shortSheet201 d b h σ η ρ j R := by
  obtain ⟨χ,hχ⟩ := hh
  have hclear (i : Idx n h) :=
    clear201 E (χ i) (primes201 d b (ρ^j) ρ)
      (sheetIntegral201 d b hb h σ _ _ (χ i) (hχ i).1)
  choose den hne hunit num heq using hclear
  exact ⟨⟨χ,den,num,hne,heq⟩,fun i => ⟨hunit i,hχ i⟩⟩

theorem sheets201 (hb : inputs d b) (η ρ : ℝ) {m : ℕ}
    (k : Option S × Gal(E/ℚ) → Fin m → ℕ)
    (hk : ∀ z j, atBand d b.family d.mesh z.1 z.2 η ρ (k z j)) :
    ∃ R : Sheets201 E S n m, ∀ h σ i, shortSheet201 d b h σ η ρ (k (h,σ) i) (R h σ i) := by
  choose R hR using fun h σ i => sheetAt201 d b hb h σ η ρ (k (h,σ) i) (hk (h,σ) i)
  exact ⟨R,hR⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sheetIntegral201
#print axioms Erdos366.Skeleton.Neutral.sheetAt201
#print axioms Erdos366.Skeleton.Neutral.sheets201
