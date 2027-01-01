import SK1656End
import SK1722End
import SK1700End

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
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1150000
set_option maxRecDepth 17000

theorem cell1737 {I K : Type} [Fintype I] [PartialOrder K] (u : Readings E I G)
    (ρ : I ≃ Fin (Fintype.card I)) (k : Fin u.A → K)
    (o : cells229 u I ≃ Fin (Fintype.card (cells229 u I)))
    (hk : ∀ x y, (k x.1.1,ρ x.1.2) < (k y.1.1,ρ y.1.2) → o x < o y)
    (hc : ∀ α i j a b, ρ i < ρ j → o ((α,i),a) < o ((α,j),b))
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
    (H b : ℝ) (i : cells229 u I) (R : Read Z.series (fun _ => u.env))
    (mid : (row229 u (ident1615 E I) i).read Z (u.floor i.1.1 + H/2) ≤ R)
    (prev : ∀ j, o j < o i →
      (row229 u (ident1615 E I) j).read Z (u.floor i.1.1 + (H/2+b)) ≤ R) :
    Read.tap (up (u.floor i.1.1 + H/2))
      (fun _ => signal u i.1.1 i.2 (ident1615 E I i.1.2)) ≤ R ∧
    (∀ y : Fin u.A × I, (k y.1,ρ y.2) < (k i.1.1,ρ i.1.2) →
      Read.tap (up (u.floor i.1.1 + H/2 + b))
        (fun _ => signal u y.1 i.2 (ident1615 E I y.2)) ≤ R) ∧
    (∀ c, ρ c < ρ i.1.2 →
      Read.tap (up (u.floor i.1.1 + H/2 + b))
        (fun _ => signal u i.1.1 i.2 (ident1615 E I c)) ≤ R) ∧
    (row229 u (ident1615 E I) i).read Z (u.floor i.1.1 + (H/2+b)) =
      Read.tap (up (u.floor i.1.1 + H/2 + b))
        (fun _ => signal u i.1.1 i.2 (ident1615 E I i.1.2)) := by
  rw [rowRead229] at mid
  refine ⟨mid, ?_, ?_, ?_⟩
  · intro y hy
    have h := prev (y,i.2) (hk (y,i.2) i hy)
    rw [rowRead229, ← add_assoc] at h
    exact h
  · intro c he
    have h := prev ((i.1.1,c),i.2) (hc i.1.1 c i.1.2 i.2 i.2 he)
    rw [rowRead229, ← add_assoc] at h
    exact h
  · rw [rowRead229, ← add_assoc]

local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

theorem frame1737 (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (Z₀ : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
    (current : ↥(D₀).positiveMass → Labels E L)
    (r : Run1530 D₀ sys p₀ pr cap Z₀ C shape current G)
    (t : List (Move1493Wide D₀ G cap)) (ht : t.length < G) (j₀ : Fin (G^2))
    (ρ : U₀ ≃ Fin (Fintype.card U₀)) :
    let q := schedule1530 D₀ sys p₀ pr cap Z₀ C shape current r t j₀
    let u := restrictTo D₀ q.p (reduced1633 d Y₀)
    let k := key1656 D₀ p₀ t q
    ∃ o : cells229 u U₀ ≃ Fin (Fintype.card (cells229 u U₀)),
      (∀ H b : ℝ, Antitone (fun z => u.floor (o.symm z).1.1 + (H/2+b))) ∧
      ∀ {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
        (H b : ℝ) (i : cells229 u U₀) (R : Read Z.series (fun _ => u.env)),
      (row229 u (ident1615 E U₀) i).read Z (u.floor i.1.1 + H/2) ≤ R →
      (∀ j, o j < o i →
        (row229 u (ident1615 E U₀) j).read Z (u.floor i.1.1 + (H/2+b)) ≤ R) →
      Read.tap (up (u.floor i.1.1 + H/2))
        (fun _ => signal u i.1.1 i.2 (ident1615 E U₀ i.1.2)) ≤ R ∧
      (∀ y : Fin q.p.A × U₀, (k y.1,ρ y.2) < (k i.1.1,ρ i.1.2) →
        Read.tap (up (u.floor i.1.1 + H/2 + b))
          (fun _ => signal u y.1 i.2 (ident1615 E U₀ y.2)) ≤ R) ∧
      (∀ c, ρ c < ρ i.1.2 →
        Read.tap (up (u.floor i.1.1 + H/2 + b))
          (fun _ => signal u i.1.1 i.2 (ident1615 E U₀ c)) ≤ R) ∧
      (row229 u (ident1615 E U₀) i).read Z (u.floor i.1.1 + (H/2+b)) =
        Read.tap (up (u.floor i.1.1 + H/2 + b))
          (fun _ => signal u i.1.1 i.2 (ident1615 E U₀ i.1.2)) := by
  intro q u k
  obtain ⟨o,hc,_,h⟩ := commonOrder1656 d sys p₀ pr cap Z₀ C shape current r t ht j₀ ρ
  refine ⟨o, ?_, ?_⟩
  · intro H b
    simpa only [add_assoc] using (h j₀).2.2 H b
  · intro v κ Z H b i R mid prev
    exact cell1737 u ρ k o (h j₀).2.1 hc Z H b i R mid prev

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cell1737
#print axioms Erdos366.Skeleton.Neutral.frame1737
