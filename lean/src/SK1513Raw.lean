import CY11Raw
import DE12Path
import SK1505End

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


open Erdos366.RawPacket
open Erdos366.MomentProof Erdos366.RingGate Erdos366.QuotientTerm
open Erdos366.RunFactors Erdos366.CascadeGate Erdos366.TwoCuts Erdos366.BaseChange
open scoped NumberField
set_option maxHeartbeats 930000
set_option maxRecDepth 16000

omit [IsGalois ℚ E] in
theorem raw1513 (S₀ : Finset ℕ) (c : L → ℝ) (d₀ p digits x₀ y₀ : ℕ)
    (hb : 0 < batch G) (H : Erdos366.UniformStep.Ready E G S₀ c d₀ p digits hb)
    (tag : L → Sector) (I : Sector) (tree : Tree L Unit)
    (ht : Ordered I tree) (lab : labels tag tree) (V : ℝ) (hx : G ≤ x₀)
    (hV : ∀ j ≤ G, ∀ l, c l * Erdos366.BatchGate.width
      (sourceH S₀ p d₀ x₀ y₀ j) p (batch G) digits + 3*(Real.log G)^3 ≤ V) :
    let s := Erdos366.BatchGate.Places E (insert p S₀)
    ∃ (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ),
      Prepared (Erdos366.RingGate.actual s hb δ h) ∧
      ∃ (M : L → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
        (start : Fin (G+1) → Cell1504 G δ tag I tree),
        ∀ i, Sized V (toFrame1505 (start i)) ∧ (start i).leaf.M = M ∧
          ∃ n : L → ↥s → ℕ,
            (∀ l v, (n l v : ℝ) = c l * Erdos366.BatchGate.lengths s
              (sourceH S₀ p d₀ x₀ y₀ i.val) p (batch G) digits v) ∧
            Erdos366.RingGate.Labels (Erdos366.RingGate.actual s hb δ h) M (start i).leaf.L n ∧
            ∀ l, LogPrices E (c l * Erdos366.BatchGate.width
              (sourceH S₀ p d₀ x₀ y₀ i.val) p (batch G) digits) (Real.log G) ((start i).leaf.L l) := by
  intro s
  obtain ⟨δ,h,hprep,M,all⟩ := H
  refine ⟨δ,h,hprep,M,?_⟩
  let ok := fun (i : Fin (G+1)) (a : Cell1504 G δ tag I tree) =>
    Sized V (toFrame1505 a) ∧ a.leaf.M = M ∧
          ∃ n : L → ↥s → ℕ,
            (∀ l v, (n l v : ℝ) = c l * Erdos366.BatchGate.lengths s
              (sourceH S₀ p d₀ x₀ y₀ i.val) p (batch G) digits v) ∧
            Erdos366.RingGate.Labels (Erdos366.RingGate.actual s hb δ h) M a.leaf.L n ∧
            ∀ l, LogPrices E (c l * Erdos366.BatchGate.width
              (sourceH S₀ p d₀ x₀ y₀ i.val) p (batch G) digits) (Real.log G) (a.leaf.L l)
  refine Classical.axiomOfChoice (r := ok) ?_
  intro i
  have hi : i.val ≤ G := Nat.le_of_lt_succ i.isLt
  obtain ⟨X,fx,nx,A,ds,hfree,hdata,hsize,hmake⟩ := all Unit tag
    (fun _ => x₀) (fun _ => y₀) (fun _ => i.val) (fun _ => hi.trans hx)
  obtain ⟨Y,fy,ny,B,j,b,z,hz⟩ := hmake I tree ht lab
  let a : Cell1504 G δ tag I tree :=
    { X := X, A := A, leaf := ds (), Y := Y, B := B, back := j, body := b,
      out := fun y => z y (), valid := hz, free := hfree }
  refine ⟨a,?_,hdata ()⟩
  exact hsize V (fun _ l => hV i.val hi l)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raw1513
