import SK242Order
import SK242Actual
import SK242Factors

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
variable {C D Y : Type} [Fintype C] [Fintype D] [Fintype Y]
  (e : C ⊕ D ≃ Y) (r : Fin (Fintype.card C) ⊕ D ≃ Fin (Fintype.card Y))
  (M : Matrix (Fin (Fintype.card C)) C (𝓞 E))
variable {I : Type} [Fintype I]

omit [IsGalois ℚ E] in
/-- Extend once, simultaneously for all prefixes, with the same admissible
entry and increment bounds. The fee is calculated within each reading. -/
theorem transfer242 (p : Plan d G) (j : Y → Alphabet d)
    (sys : WindowPrice.System E) (pr : Finset Nat.Primes)
    (mesh : Mesh) (m : ℕ) (q : Y → Profile I) (s : Y → ℝ)
    {B H : ℝ} (hB : 1 ≤ B) (hH : 0 ≤ H)
    (hm : Function.Bijective M.mulVec) (hb : boundedEntries M B)
    (h : Fin (Fintype.card C) → ℝ) (ha : Antitone h) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ H) :
    ∃ (N : Matrix (Fin (Fintype.card Y)) Y (𝓞 E)) (k : Fin (Fintype.card Y) → ℝ),
      Function.Bijective N.mulVec ∧ boundedEntries N B ∧ Antitone k ∧
      (∀ i, 0 ≤ k i ∧ k i ≤ H) ∧ ∀ l : ℕ,
      let f := restrictTo d p j
      let u := restrictTo d p (j ∘ fun c => e (.inl c))
      increment f sys pr l N k -
        (∑ i, k i * (fee f pr l + gamma N s (· < ·) i - discount212 mesh m q N i)) =
      increment u sys pr l M h -
        ∑ i, h i * (fee u pr l + gamma M (fun c => s (e (.inl c))) (· < ·) i -
          discount212 mesh m (fun c => q (e (.inl c))) M i) := by
  obtain ⟨r,hr,hl⟩ := order242 e
  obtain ⟨hk,hk'⟩ := depths242 r hr hl hH h ha hh
  refine ⟨_,_,bijective242 e r M hm,entries242 e r M hB hb,hk,hk',?_⟩
  intro l f u
  exact congrArg₂ (· - ·) (actual242 d e r M p j sys pr l hm h (fun i => (hh i).1))
    (forecast242 e r M hr hm mesh m q s (fee f pr l) h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.transfer242
