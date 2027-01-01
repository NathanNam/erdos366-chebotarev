import SK1712End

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


variable {ι : Type} {u : Ultrafilter ι} {Λ : Series u}
  {V U T₀ : Type} [Finite V] [Nonempty V] [Finite U] [Nonempty U] [Finite T₀] [Nonempty T₀]

structure Attachment1724 (D : Env T₀) (A : Env V) (B : Env U) (σ : T₀ → V × U)
    (F R : Read Λ (fun _ => D)) (Q : Read Λ (fun _ => B)) where
  C : Type
  [fin : Finite C]
  [add : AddCommGroup C]
  I : Sector
  probe : Probe Λ I (fun _ => C)
  left : V → C
  right : U → C
  tl : A.Typed I left
  tr : B.Typed I right
  eq : probe.read (fun _ => right) = Q
  mid : Read.Interp (1/2) F R
    ((probe.read (fun _ z => left z.1 + right z.2) : Read Λ (fun _ => A.prod B)).comap
      (fun _ => σ))

open Erdos366.MixedGate Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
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

theorem batch1724 (pr : Finset Nat.Primes) (l : ℕ)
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
    ∀ (L₁ : Read Z.series (fun _ => u.env)) {c b : Family u.Ω} {ε : ℝ},
      L₁.Realizes (fun i => b (Z.series.lab i)) →
      (u.background.read Z).Realizes (fun i => c (Z.series.lab i)) →
      Covers Z u.env c b ε →
    ∀ {J : Type} [Fintype J] (Q : J → Read Z.series (fun _ => r.env)),
      (∀ j, Nonempty (Attachment1724 u.env x₁.env r.env (isolate232 D₁ p j₁ e₁)
        (L₁ ⊔ (P + extension u A hf).read Z) ((P + extension u A hr).read Z) (Q j))) →
      ((middle1638 u pr l (H/2)).read Z).cost +
        ((S₀ ⊔ Finset.univ.sup Q).cost - S₀.cost) ≤
      (1/2 : ℝ) • (((P + extension u (pad232 (Equiv.refl (Alphabet d ⊕ Y₀)) M) hf).read Z).cost +
        ((P + extension u (T.submatrix e.symm id) (levels1606 d e H h)).read Z).cost) + Asymptotic.const Z.U ε := by
  intro u₁ x₁ r e A P hf hr S₀ L₁ c b ε hp hb hc J inst Q hQ
  let a := fun j => Classical.choice (hQ j)
  let : ∀ j, Finite (a j).C := fun j => (a j).fin
  let : ∀ j, AddCommGroup (a j).C := fun j => (a j).add
  have hi := covered1712 d pr l p hm hq cert H h ha hh Z L₁ hp hb hc
    (Finset.univ : Finset J) (F:=fun j _ => (a j).C) (I:=fun j => (a j).I)
    (fun j => (a j).probe) (fun j _ => (a j).left) (fun j _ => (a j).right)
    (fun j _ => .of_forall fun _ => (a j).tl) (fun j _ => .of_forall fun _ => (a j).tr)
    (fun _ => L₁ ⊔ (P + extension u₁ A hf).read Z)
    (fun _ => (P + extension u₁ A hr).read Z)
    (fun j _ => (a j).mid) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have eq : (fun j => ((a j).probe.read (fun _ => (a j).right) :
      Read Z.series (fun _ => r.env))) = Q := funext fun j => (a j).eq
  rw [eq] at hi
  exact hi

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Attachment1724
#print axioms Erdos366.Skeleton.Neutral.batch1724
