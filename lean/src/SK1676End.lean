import SK1676Load
import SK1675End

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


open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 3400000
set_option maxRecDepth 12600

open Erdos366.Rho Erdos366.SplitDigits Erdos366.BatchGate Erdos366.Columns OAI.NumberTheory.Beal.Profile
open Global366.GainLink.Packet

variable (p : Plan d G) {C : Type} [Fintype C] (ι : C → Alphabet d) (b : Fin (batch G)) {J : Type} [Fintype J]
    (M : Matrix J (C) (𝓞 E)) (z : Fin p.A × J)
    (earlier : Fin p.A × J → Prop)
open WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (pr : Finset Nat.Primes) (l : ℕ)
    {β : Type} {j N r s : ℕ}
    (F : Gal(E/ℚ) → Finset β) (B : Gal(E/ℚ) → β → Band) (o : Gal(E/ℚ) → β → ℕ)

variable (Q : Finset ℕ) (t : Gal(E/ℚ) → β → ℝ) (m : residueSlots1672 E Q → ℝ)
attribute [local instance] finite1672 nonempty1672

theorem charged1676 (R : Read Z.series (fun _ => (restrictTo d p ι).env))
    (D : (E →+* ℂ) → ℝ) (h : ℝ)
    (c : (E →+* ℂ) → Fin p.A × J → ℂ) (V : (E →+* ℂ) → Fin p.A × C → ℂ)
    (w : Fin p.A × C → ℝ)
    (hs : ∀ σ j, c σ j ≠ 0 → earlier j)
    (hc : ∀ (σ : E →+* ℂ) (i : Fin p.A × C),
      σ ((p.mix z.1 i.1 * M z.2 i.2 : 𝓞 E) : E) =
        (∑ j, c σ j * σ ((p.mix j.1 i.1 * M j.2 i.2 : 𝓞 E) : E)) + V σ i)
    (hv : ∀ σ, (∑ i, ‖V σ i‖^2 * (w i)^2) ≤ Real.exp (D σ)^2)
    (hf : ∀ σ i, (𝔼 x, ‖output1676 d p ι b σ i x‖^2) ≤ (w i * Real.exp h)^2)
    {a u : ℝ} (ha : 0 ≤ a) (hab : a ≤ u) (hu : u ≤ (G:ℝ)^250)
    (hD : ∀ σ, 0 ≤ D σ + h - Real.log (modulus pr l))
    (hZ : ∀ σ, ModO.repConstant (RingOfIntegers.basis E) * ((v.resPrime.val:ℝ)^j * ∏ q ∈ Q, (q:ℝ)) ≤
      Real.exp (D σ + h - Real.log (modulus pr l)))
    (hp : (prefixes (restrictTo d p ι) pr l).read Z ≤ R)
    (hj : ∀ j : Fin p.A × J, earlier j →
      Read.tap (up u) (fun _ => signal (restrictTo d p ι) j.1 b (M j.2)) ≤ R)
    (h₀ : Read.tap (up a) (fun _ => signal (restrictTo d p ι) z.1 b (M z.2)) ≤ R)
    (sp : Split E v.resPrime.val) (hκ : 0 < κ) (hj₁ : 1 ≤ j)
    (hn : 1 ≤ N) (hr : j+N-1 ≤ r) (hs₁ : r < s)
    (hunit : ¬v.resPrime.val ∣ modulus pr l)
    (ho : ∀ g, ∀ i ∈ F g, o g i ∈ Set.Icc 1 j)
    (hQ : ∀ q ∈ Q, q ≠ 0 ∧ q ≠ v.resPrime.val)
    (hpQ : ∀ x : residueSlots1672 E Q, residueMap x.2.val (modulus pr l : 𝓞 E) ≠ 0)
    (ht : ∀ g, ∀ i ∈ F g, t g i ∈ Set.Icc a u)
    (hm : ∀ x, m x ∈ Set.Icc a u)
    (hy : ∀ x, Read.tap (up (m x)) (fun _ y =>
      residueMap x.2.val (signal (restrictTo d p ι) z.1 b (M z.2) y)) ≤ R)
    (hb : ∀ g, ∃ b : Set ℝ, IsBand b ∧ SimpleBand (v.resPrime.val:ℝ) b ∧
      ∀ i ∈ F g, (B g i : Set ℝ) ⊆ b)
    (he : ∀ g, ∀ i ∈ F g, (B g i).hi * t g i ≤ Erdos366.Rho.top v.resPrime N r s)
    (hx : ∀ g, ∀ i ∈ F g,
      (arithmetic Z p.out (incl v) g 0 (o g i) r s ((B g i).up 0 (t g i))).read
        (fun _ y => modO (v.resPrime.val^r) (signal (restrictTo d p ι) z.1 b (M z.2) y)) ≤ R) :
    (R ⊔ Read.tap (up u) (fun _ => signal (restrictTo d p ι) z.1 b (M z.2))).cost - R.cost ≤
      Asymptotic.const Z.U (p.out.mass*((u-a) * (∑ σ,
        (D σ + h - Real.log (modulus pr l) + Real.log 2 + 7)) -
          ((∑ g, area1668 (F g) (B g) (o g) (fun i => t g i - a) j) +
            ∑ x : residueSlots1672 E Q, (m x - a) * Real.log (Nat.card (rf186 x.2.val))))) := by
  let : Fintype (codes1672 v j Q) := Fintype.ofFinite _
  obtain ⟨y,S₁,T,size,base,force,cost⟩ :=
    fresh1675 Z p.out Q F B o t sp hκ hj₁ hn hr hs₁ ha (modulus pr l) hunit hQ hpQ ho hb ht he
      R (signal (restrictTo d p ι) z.1 b (M z.2))
      (literal (restrictTo d p ι) z.1 b (M z.2)).typed m hm hy hx
  have hsize (σ : E →+* ℂ) :
      (𝔼 t, ‖σ (y t) - (0:ℂ)‖^2) ≤ Real.exp (D σ + h - Real.log (modulus pr l))^2 := by
    simp only [sub_zero]
    exact Finset.expect_le Finset.univ_nonempty fun t _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((size t σ).trans (hZ σ)) 2
  have upBound := loaded1676 d p ι b M z earlier Z pr l R S₁ T y (fun _ => 0)
    D h c V w hs hc hv hf hab hu hD Env.typed_atom hsize hp hj h₀ base force
  rw [cost,← map_sub] at upBound
  refine upBound.trans (le_of_eq ?_)
  apply congrArg (Asymptotic.const Z.U)
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.charged1676
