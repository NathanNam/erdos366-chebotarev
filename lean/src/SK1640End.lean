import SK1640Projection
import SK1638End
import SK1639End
import SK1615Choice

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
open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1350000
set_option maxRecDepth 13400
local notation "Y₀" => Extra (Padded d)
local notation "N" => Count d
local notation "J₀" => Fin (Fintype.card (Alphabet d ⊕ Y₀))
variable {D₀ B δ : ℝ} {M : Rows d} {q : Fin (Count d) → ℕ}
    {R : Matrix (Fin (Count d)) (Fin (Count d)) (𝓞 E)} {U : Matrix (Fin (Count d)) (Extra (Padded d)) (𝓞 E)}
    {T : Matrix (Fin (Count d) ⊕ (Extra (Padded d))) (Alphabet d ⊕ (Extra (Padded d))) (𝓞 E)}
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀
local notation "D₁" => blank1593 d Y₀
local notation "j₁" => spare1595 d Y₀
local notation "e₁" => Equiv.symm (Equiv.sumAssoc (Padded d) (Tail (Padded d) (Coord n S)) Y₀)

theorem decouple1640 (pr : Finset Nat.Primes) (l : ℕ)
    (p : Plan D₁ G)
    (hm : Function.Injective M.mulVec) (hq : admissiblePrimes E G q)
    (cert : retained1594 G (scaledMass d) D₀ B δ M q R U T)
    (H : ℝ) (h : Fin N → ℝ) (ha : Antitone h) (hh : ∀ i, h i ≤ H)
    {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) :
    let u := restrictTo D₁ p j₁
    let x₁ := restrictTo D₁ p (j₁ ∘ fun c : Padded d => e₁ (Sum.inl c))
    let r := restrictTo D₁ p (j₁ ∘ fun b : U₀ => e₁ (Sum.inr b))
    let e := index1604 d
    let A := common1616 R U M
    let P := base u pr l
    let hf := Sum.elim h (fun _ : Y₀ => H)
    let hr := Sum.elim (fun i => H-h i) (fun _ : Y₀ => 0)
    let S₀ := (middle1638 r pr l (H/2)).read Z
    ∀ {J : Type} (s : Finset J) {F : J → Z.ι → Type}
      [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)] {I : J → Sector}
      (Q : ∀ j, Probe Z.series (I j) (F j))
      (f : ∀ j (_i : Z.ι), x₁.Ω → F j _i) (g : ∀ j (_i : Z.ι), r.Ω → F j _i),
      (∀ j ∈ s, ∀ᶠ i in Z.U, x₁.env.Typed (I j) (f j i)) →
      (∀ j ∈ s, ∀ᶠ i in Z.U, r.env.Typed (I j) (g j i)) →
      ∀ X Y : Read Z.series (fun _ => u.env),
      Read.Interp (1/2) X Y
        ((s.sup (fun j => (Q j).read (fun i z => f j i z.1 + g j i z.2)) :
          Read Z.series (fun _ => x₁.env.prod r.env)).comap (fun _ => isolate232 D₁ p j₁ e₁)) →
      X ≤ (P + extension u A hf).read Z → Y ≤ (P + extension u A hr).read Z →
      ((middle1638 u pr l (H/2)).read Z).cost +
        ((S₀ ⊔ s.sup (fun j => (Q j).read (g j))).cost - S₀.cost) ≤
      (1/2 : ℝ) • (((P + extension u (pad232 (Equiv.refl (Alphabet d ⊕ Y₀)) M) hf).read Z).cost +
        ((P + extension u (T.submatrix e.symm id) (levels1606 d e H h)).read Z).cost) := by
  intro u x₁ r e A P hf hr S₀ J s F inst₁ inst₂ I Q f g h₁ h₂ X Y hx hy hz
  have hi := original1637 d pr l u hm hq cert H h ha hh Z X Y _ hx hy hz
  rw [← identEq1615 E (Alphabet d ⊕ Y₀)] at hi
  exact split1639 ((middle1638 x₁ pr l (H/2)).read Z) S₀ s Q f g h₁ h₂
    (fun _ => isolate232 D₁ p j₁ e₁) (.of_forall fun _ => isolateEnv232 D₁ p j₁ e₁)
    ((middle1638 u pr l (H/2)).read Z) (midpoint1638 D₁ p j₁ e₁ pr l (H/2) Z) _ _ hi

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.decouple1640
