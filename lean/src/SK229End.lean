import SK229Clips
import SK229Pure
import SK228End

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



open Global366.GainLink.Packet
open scoped BigOperators
variable {K I J : Type} [Fintype K] [Fintype I] [Fintype J]
  (p : Plan d G) (sys : WindowPrice.System E) (p₀ : ℕ → ℕ)
  (pr : Finset Nat.Primes) (l : ℕ) (M : Rows d) (word : Fin p.A ≃ (K → I)) (W₀ : ℝ)
  (D : Mesh) (m : ℕ) (q : K → I → Profile J)
  (A : K → Matrix (Fin (Fintype.card I)) I (𝓞 E))
  (ord : K → I ≃ Fin (Fintype.card I)) (Z : Finset I)

omit [IsGalois ℚ E] in
/-- The four endpoint and sweep inequalities at the actual packet
plan, under isolated-packet bounds and single-coordinate inputs. -/
theorem edges229 [Nonempty (Fin (Count d))] (v : FinPlace E)
    (hm : Function.Bijective M.mulVec)
    (hq : ∀ k i, D.Step (q k i)) (hl : ∀ k i g u, q k i g u ≤ m)
    (hA : ∀ k, Function.Bijective (A k).mulVec)
    (hw : ∀ a, p.width a = W₀ + ∑ k, if word a k ∈ Z then -reserveDepth d p₀ G else 0)
    (u : Fin p.A × Fin (Count d) → ℝ) (H R e : ℝ)
    {Y : Type} [PartialOrder Y] (key : Fin p.A × Fin (Count d) → Y)
    (hk : Function.Injective key) (hu : ∀ i j, key i ≤ key j → u j ≤ u i) :
    let r := XZ d p
    let w := widths212 D m q A ord Z (reserveDepth d p₀ G)
    let w' : Fin p.A × Fin (Count d) → ℝ := fun i =>
      commonWidth187 E pr l word W₀ w i.1 + selectedWidth187 d p₀ G M i.2
    let μ := 𝔼 i, u i
    let lo : Fin p.A × Fin (Count d) → ℝ := fun _ => μ - radius203 G H
    let hi : Fin p.A × Fin (Count d) → ℝ := fun _ => μ + radius203 G H
    (∀ t ∈ ({μ - radius203 G H, μ + radius203 G H} : Set ℝ), ∀ a c,
      |pieceNet228 d p sys pr l t a c -
        t * chargeWidth228 d p pr l (reserveDepth d p₀ G) a c| ≤ e) →
    (∀ o : cells229 r (Fin (Count d)) ≃ Fin (Fintype.card (cells229 r (Fin (Count d)))),
      (∀ i j, key i.1 < key j.1 → o i < o j) →
      Antitone (fun k => u (o.symm k).1) →
      step229 r M pr l v o lo (u ⊔ lo) w' R e ∧
      step229 r M pr l v o (u ⊓ hi) hi w' R e) →
    edges203 G H (Count d * R) (Count d * e) u
      (value228 r sys pr l M (debit228 d p id sys pr l))
      (rowWeight228 d p p₀ pr l M word W₀ D m q A ord Z) 0 := by
  intro r w w' μ lo hi hb hs
  have hc := clips229 r M pr l sys v (pure229 d p id pr l) u w' H R e
    (debit228 d p id sys pr l) key hk hu
  simp only [Fintype.card_fin] at hc
  have he := endpoint228 d p sys p₀ pr l M word W₀ D m q A ord Z hm hq hl hA hw
  refine hc ?_ ?_ hs
  · exact (le_abs_self _).trans (he _ e (hb _ (Set.mem_insert _ _)))
  · have hi' := he (μ + radius203 G H) e (hb _ (by simp))
    rw [abs_sub_comm] at hi'
    exact (le_abs_self _).trans hi'


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.edges229
