import SK1556End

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


section
open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 3400000
set_option maxRecDepth 12600

omit [IsGalois ℚ E]
open Global366.GainLink.Packet

variable (p : Plan d G) {C : Type} [Fintype C] (ι : C → Alphabet d) (b : Fin (batch G))

def output1676 (σ : E →+* ℂ) (i : Fin p.A × C)
    (x : (p.pkt i.1 (ι i.2)).Ω) : ℂ := σ ((p.pkt i.1 (ι i.2)).value b x)

variable {J : Type} [Fintype J]
    (M : Matrix J (C) (𝓞 E)) (z : Fin p.A × J) (m : ℕ)
    (earlier : Fin p.A × J → Prop)

def remember1676 (x : (restrictTo d p ι).Ω) : ((Fin p.A × J) → 𝓞 E) × ModO E m :=
  (fun j => if earlier j then signal (restrictTo d p ι) j.1 b (M j.2) x else 0,
   modO m (signal (restrictTo d p ι) z.1 b (M z.2) x))

omit [Fintype J] in
theorem typed1676 :
    (restrictTo d p ι).env.Typed p.out (remember1676 d p ι b M z m earlier) := by
  intro x y h
  have same (j : Fin p.A × J) : signal (restrictTo d p ι) j.1 b (M j.2) x =
      signal (restrictTo d p ι) j.1 b (M j.2) y :=
    (literal (restrictTo d p ι) j.1 b (M j.2)).typed h
  apply Prod.ext
  · funext j
    simp only [remember1676, same j]
  · exact congrArg (modO m) (same z)

omit [Fintype J] in
theorem divisible1676 : ∀ x y,
    remember1676 d p ι b M z m earlier x = remember1676 d p ι b M z m earlier y →
    (m : 𝓞 E) ∣ signal (restrictTo d p ι) z.1 b (M z.2) x - signal (restrictTo d p ι) z.1 b (M z.2) y := by
  intro x y h
  rw [← modO_eq_zero,map_sub,sub_eq_zero]
  exact congrArg Prod.snd h

omit [Fintype J] in
theorem signalSum1676 (σ : E →+* ℂ) (x : (restrictTo d p ι).Ω) :
    σ (signal (restrictTo d p ι) z.1 b (M z.2) x) =
    ∑ i : Fin p.A × C,
      σ ((p.mix z.1 i.1 * M z.2 i.2 : 𝓞 E) : E) * σ ((restrictTo d p ι).value i.1 b i.2 x) := by
  let f := σ.comp (algebraMap (𝓞 E) E)
  change f (∑ a : Fin p.A, ∑ l : C,
    p.mix z.1 a * (M z.2 l * (restrictTo d p ι).value a b l x)) =
    ∑ i : Fin p.A × C,
      f (p.mix z.1 i.1 * M z.2 i.2) * f ((restrictTo d p ι).value i.1 b i.2 x)
  rw [Fintype.sum_prod_type]
  simp only [map_sum, map_mul, mul_assoc]

theorem decomposition1676 (c : (E →+* ℂ) → Fin p.A × J → ℂ)
    (v : (E →+* ℂ) → Fin p.A × C → ℂ)
    (hs : ∀ σ j, c σ j ≠ 0 → earlier j)
    (hc : ∀ (σ : E →+* ℂ) (i : Fin p.A × C),
      σ ((p.mix z.1 i.1 * M z.2 i.2 : 𝓞 E) : E) =
        (∑ j, c σ j * σ ((p.mix j.1 i.1 * M j.2 i.2 : 𝓞 E) : E)) + v σ i) :
    ∀ (σ : E →+* ℂ) x, σ (signal (restrictTo d p ι) z.1 b (M z.2) x) =
      estimate1556 d p m c σ (remember1676 d p ι b M z m earlier x) +
      ∑ i, v σ i * output1676 d p ι b σ i (x i) := by
  intro σ x
  let f (j : Fin p.A × J) (i : Fin p.A × C) :=
    σ ((p.mix j.1 i.1 * M j.2 i.2 : 𝓞 E) : E)
  let y (i : Fin p.A × C) := σ ((restrictTo d p ι).value i.1 b i.2 x)
  have h : estimate1556 d p m c σ (remember1676 d p ι b M z m earlier x) =
      ∑ i, (∑ j, c σ j * f j i) * y i := by
    simp only [estimate1556,Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i j => c σ j * f j i * y i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : c σ j = 0
    · simp [hj]
    simp only [remember1676, ite_eq_left (hs σ j hj)]
    rw [signalSum1676 d p ι b M j σ x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ (f j i) (y i)).symm
  rw [h,signalSum1676 d p ι b M z σ x,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc σ i, add_mul]
  rfl
end

section
open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 3400000
set_option maxRecDepth 12600

omit [IsGalois ℚ E]
open Global366.GainLink.Packet

variable (p : Plan d G) {C : Type} [Fintype C] (ι : C → Alphabet d) (b : Fin (batch G)) {J : Type} [Fintype J]
    (M : Matrix J (C) (𝓞 E)) (z : Fin p.A × J) (m : ℕ)
    (earlier : Fin p.A × J → Prop)
open WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (pr : Finset Nat.Primes) (l : ℕ)
  (R : Read Z.series (fun _ => (restrictTo d p ι).env)) {u : ℝ}

omit [Fintype J] in
theorem prefix1676 (hp : (prefixes (restrictTo d p ι) pr l).read Z ≤ R) (hu : u ≤ (G:ℝ)^250) :
    Read.tap (up u) (fun _ x => modO (modulus pr l) (signal (restrictTo d p ι) z.1 b (M z.2) x)) ≤ R := by
  have : NeZero (modulus pr l) := ⟨(modulusPositive pr l).ne'⟩
  refine Read.le_iff.mpr fun W x hx => ?_
  have h := hx.mono hp
  rw [prefixes,seesGrid] at h
  let r := restrictTo d p ι
  have avail : W.HasTapMod (.full r.out) u (modulus pr l)
      (fun i w => signal r z.1 b (M z.2) (x i w)) := by
    apply World.hasTapMod_pointwise_sum (x := fun a i w =>
      ∑ c, r.mix z.1 a * (M z.2 c * r.value a b c (x i w)))
    intro a _
    apply World.hasTapMod_pointwise_sum (x := fun c i w =>
      r.mix z.1 a * (M z.2 c * r.value a b c (x i w)))
    intro c _
    have cell := ((seesCell Z _ _).mp (h.2 a b c)).2
    exact ((cell.mono hu).mul_left (M z.2 c)).mul_left (r.mix z.1 a)
  exact World.sees_tap.mpr ⟨hx.assigns,avail.at_mod avail.typed⟩

theorem high1676 (hp : (prefixes (restrictTo d p ι) pr l).read Z ≤ R) (hu : u ≤ (G:ℝ)^250)
    (hj : ∀ j : Fin p.A × J, earlier j →
      Read.tap (up u) (fun _ => signal (restrictTo d p ι) j.1 b (M j.2)) ≤ R) :
    Read.tap (up u) (fun _ => remember1676 d p ι b M z (modulus pr l) earlier) ≤ R := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have residue := (World.sees_tap.mp (hx.mono (prefix1676 d p ι b M z Z pr l R hp hu))).2
  have saved : W.At (X := fun _ => Fin p.A × J → 𝓞 E) (up u)
      (fun i w j => if earlier j then signal (restrictTo d p ι) j.1 b (M j.2) (x i w) else 0) := by
    apply World.at_pi.mpr
    intro j
    by_cases he : earlier j
    · simp only [ite_eq_left he]
      exact (World.sees_tap.mp (hx.mono (hj j he))).2
    · simp only [ite_eq_right he]
      exact W.at_const _ _
  exact World.sees_tap.mpr ⟨hx.assigns,saved.pair residue⟩
end

section
open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 3400000
set_option maxRecDepth 12600

omit [IsGalois ℚ E]
open Global366.GainLink.Packet

variable (p : Plan d G) {C : Type} [Fintype C] (ι : C → Alphabet d) (b : Fin (batch G)) {J : Type} [Fintype J]
    (M : Matrix J (C) (𝓞 E)) (z : Fin p.A × J) (m : ℕ)
    (earlier : Fin p.A × J → Prop)
open WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (pr : Finset Nat.Primes) (l : ℕ)
    {Y : Type} [Fintype Y] [Nonempty Y] {B : Env Y}

theorem loaded1676 (R : Read Z.series (fun _ => (restrictTo d p ι).env))
    (S₁ T : Read Z.series (fun _ => B)) (noise : Y → 𝓞 E)
    (μ : (E →+* ℂ) → ℂ) (D : (E →+* ℂ) → ℝ) (h : ℝ)
    (c : (E →+* ℂ) → Fin p.A × J → ℂ) (V : (E →+* ℂ) → Fin p.A × C → ℂ)
    (w : Fin p.A × C → ℝ)
    (hs : ∀ σ j, c σ j ≠ 0 → earlier j)
    (hc : ∀ (σ : E →+* ℂ) (i : Fin p.A × C),
      σ ((p.mix z.1 i.1 * M z.2 i.2 : 𝓞 E) : E) =
        (∑ j, c σ j * σ ((p.mix j.1 i.1 * M j.2 i.2 : 𝓞 E) : E)) + V σ i)
    (hv : ∀ σ, (∑ i, ‖V σ i‖^2 * (w i)^2) ≤ Real.exp (D σ)^2)
    (hf : ∀ σ i, (𝔼 x, ‖output1676 d p ι b σ i x‖^2) ≤ (w i * Real.exp h)^2)
    {a u : ℝ} (hab : a ≤ u) (hu : u ≤ (G:ℝ)^250)
    (hD : ∀ σ, 0 ≤ D σ + h - Real.log (modulus pr l))
    (hz : B.Typed p.out noise)
    (hZ : ∀ σ : E →+* ℂ,
      (𝔼 t, ‖σ (noise t) - μ σ‖^2) ≤ Real.exp (D σ + h - Real.log (modulus pr l))^2)
    (hp : (prefixes (restrictTo d p ι) pr l).read Z ≤ R)
    (hj : ∀ j : Fin p.A × J, earlier j →
      Read.tap (up u) (fun _ => signal (restrictTo d p ι) j.1 b (M j.2)) ≤ R)
    (h₀ : Read.tap (up a) (fun _ => signal (restrictTo d p ι) z.1 b (M z.2)) ≤ R)
    (hn : Read.tap (up a) (fun _ => noise) ≤ S₁)
    (hT : T.right (fun _ => (restrictTo d p ι).env) ≤ prior213 R S₁ ⊔
      Read.tap (up u) (fun _ => plus213 (signal (restrictTo d p ι) z.1 b (M z.2)) noise (modulus pr l))) :
    (R ⊔ Read.tap (up u) (fun _ => signal (restrictTo d p ι) z.1 b (M z.2))).cost - R.cost ≤
      Asymptotic.const Z.U (p.out.mass*(u-a)* ∑ σ,
        (D σ + h - Real.log (modulus pr l) + Real.log 2 + 7)) -
        ((S₁ ⊔ T).cost - S₁.cost) := by
  exact sweep213 (I := Fin p.A × C)
    (X := fun i => (p.pkt i.1 (ι i.2)).Ω) (A := (restrictTo d p ι).env) (J := p.out)
    R S₁ T (signal (restrictTo d p ι) z.1 b (M z.2)) noise (modulusPositive pr l).ne'
    (remember1676 d p ι b M z (modulus pr l) earlier)
    (estimate1556 d p (modulus pr l) c) μ D h V (output1676 d p ι b) w
    (divisible1676 d p ι b M z (modulus pr l) earlier)
    (decomposition1676 d p ι b M z (modulus pr l) earlier c V hs hc)
    hv hf hab hD (literal (restrictTo d p ι) z.1 b (M z.2)).typed
    (typed1676 d p ι b M z (modulus pr l) earlier) hz hZ h₀ hn
    (high1676 d p ι b M z earlier Z pr l R hp hu hj) hT
end

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.output1676
#print axioms Erdos366.Skeleton.Neutral.remember1676
#print axioms Erdos366.Skeleton.Neutral.typed1676
#print axioms Erdos366.Skeleton.Neutral.divisible1676
#print axioms Erdos366.Skeleton.Neutral.signalSum1676
#print axioms Erdos366.Skeleton.Neutral.decomposition1676
#print axioms Erdos366.Skeleton.Neutral.prefix1676
#print axioms Erdos366.Skeleton.Neutral.high1676
#print axioms Erdos366.Skeleton.Neutral.loaded1676
