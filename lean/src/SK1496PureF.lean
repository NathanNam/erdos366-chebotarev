import SK1496PureD
import SK1496PureE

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


open Finset Module
open Global366.GainLink.Packet

variable (r : Matrix (Padded d) (Coord n S) (𝓞 E))
    (xo : Padded d ≃ Fin (Fintype.card (Padded d)))
    (yo : Coord n S ≃ Fin (Fintype.card (Coord n S)))

local notation "ord" => pureOrder1496 d xo yo
local notation "M₀" => pureMatrix1496 d r xo yo

omit [IsGalois ℚ E] in
theorem pureForecast1496 (hr : rowConditions d r) (b D₀ H : ℝ) (t : Coord n S → ℝ) :
    let h : Current d → ℝ := Sum.elim (fun _ => H) t
    let q := fun c => marks242 d (onX d c)
    let s := fun c => factors (scaledMass d) D₀ (onX d c)
    (∑ i, (h ∘ (ord).symm) i * (b + gamma M₀ s (· < ·) i -
      discount212 d.mesh (Fintype.card L) q M₀ i)) =
      testForecast d (pureBasis d r) (pureBefore d xo yo) b h -
        ∑ j, t j * pureBeta d r yo j := by
  intro h q s
  have he : s = Sum.elim (fun i : Padded d => Real.exp (scaledMass d i)) (fun _ => 1) := by
    funext i
    cases i <;> rfl
  have hγ (i : Current d) :
      gamma M₀ s (· < ·) (ord i) = gamma (pureBasis d r) s (pureBefore d xo yo) i := by
    rw [pureMatrix1496,logRead _ _ _ _ (pureLtSymm1496 d xo yo),Equiv.symm_apply_apply]
  have hd (i : Current d) := pureDiscount1496 d r xo yo hr i
  rw [← (ord).sum_comp]
  unfold q
  simp only [hγ, hd, Function.comp_apply, Equiv.symm_apply_apply, mul_sub, sum_sub_distrib]
  rw [he]
  unfold testForecast
  congr 1
  simp only [Fintype.sum_sum_type,h,Sum.elim_inl,Sum.elim_inr,mul_zero,
      sum_const_zero,zero_add]

omit [IsGalois ℚ E] in
theorem pureTests1496 (hr : rowConditions d r)
    (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (cap : ℝ) (hp : 0 < cap) (q : ∀ G, Plan d G)
    (hc : costClause d sys p₀ pr cap (fun G => XZ d (q G))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ G : ℕ in atTop,
    ∀ H : ℝ, 0 ≤ H → H ≤ cap → ∀ t : Coord n S → ℝ,
      (∀ j, 0 ≤ t j ∧ t j ≤ H) → (∀ i j, yo i < yo j → t j ≤ t i) →
      let h : Current d → ℝ := Sum.elim (fun _ => H) t
      |prefixMean G (fun l =>
        increment (first d (q G)) sys pr l (pureBasis d r) h -
          (testForecast d (pureBasis d r) (pureBefore d xo yo) (fee (first d (q G)) pr l) h -
            ∑ j, t j * pureBeta d r yo j))| ≤ ε := by
  intro ε he
  filter_upwards [hc ε he,pureEntry1496 d r xo yo] with G hG hb
  intro H h0 hH t ht hm h
  let e : Current d ⊕ Current d ≃ Alphabet d :=
    Equiv.sumAssoc (Padded d) (Coord n S) (Current d)
  have hx : (fun c => e (.inl c)) = onX d := by
    funext c
    cases c <;> rfl
  obtain ⟨ha,hb'⟩ := pureHeights1496 d xo yo h0 hH t ht hm
  obtain ⟨M,k,hM,hB,hk,hk',hs⟩ := full242 d e (q G) sys p₀ pr
    (Real.one_le_exp (sq_nonneg (G:ℝ))) hp.le M₀
    (pureBijective1496 d r xo yo) hb (h ∘ (ord).symm) ha hb'
  have huse := hG M hM hB k hk hk'
  rw [hs] at huse
  apply le_trans _ huse
  apply le_of_eq
  apply congrArg (fun f => |prefixMean G f|)
  funext l
  have hw (c : Current d) : e (.inl c) = onX d c := congrFun hx c
  simp only [hw, pureIncrement1496 d r xo yo]
  exact congrArg (fun x => increment (first d (q G)) sys pr l (pureBasis d r) h - x)
    (pureForecast1496 d r xo yo hr (fee (first d (q G)) pr l)
      (reserveDepth d p₀ G) H t).symm


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pureForecast1496
#print axioms Erdos366.Skeleton.Neutral.pureTests1496
