import SK1166Power
import SK1093End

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
open Finset Real Sensor Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs
open ProbeCalculus.Internal.Ctx
set_option maxHeartbeats 7100000
set_option maxRecDepth 41000
variable {U : Type} [Fintype U] (I : Sector)

section
variable {D Y : Type} [Finite D] [Nonempty D] [Finite Y] [Nonempty Y]
    {K : PriceModel}

theorem floorPower1166 (h : U → ℝ) (hh : ∀ k, 0 ≤ h k)
    (A : Env D) {b : Body K D} (hb : b.Sep)
    (q : Body K (D × (U → Y))) :
    (joined1008 h b q + Body.tap K 0 Prod.snd).cost
      (A.prod (Env.pi (fun _ : U => Env.atom I Y))) =
    (joined1008 h b q).cost (A.prod (Env.pi (fun _ : U => Env.atom I Y))) := by
  let y := fun k (z : D × (U → Y)) => z.2 k
  have ht (k : U) : joined1008 h b q + Body.tap K (up (h k)) (y k) =
      joined1008 h b q := by
    rw [joined1008,add_right_comm]
    exact congrArg (· + q) (hold1093 (b.comap Prod.fst) h y k)
  have he := assemble1092 (A.prod (Env.pi (fun _ : U => Env.atom I Y)))
    (joined1008 h b q) (I:=fun _ => I) (a:=0) y Prod.snd (sep1008 h hb q)
    (fun k _ _ e => e.2 k le_rfl) ht hh (fun _ _ e => funext e)
  rwa [up_zero] at he
end

variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X T : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {A : ∀ j, Env (X j)} {Γ : ProbeCalculus.Internal.Ctx C T} {p : ∀ j, T j → X j}
    (Y : ι → Type) [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)] (h : U → ℝ)

/-- The independent symbol factor is introduced with a zero-site tap
in the reading calculus. Its cost in the shifted raw sensor is zero. -/
theorem rawPower1166 (hx : Γ.Assigns A p) (hh : ∀ k, 0 ≤ h k)
    {Q : Read C (fun j => (A j).prod (Env.pi (fun _ : U => Env.atom I (Y j))))}
    {q : ∀ j, Body (C.lab j) (X j × (U → Y j))}
    (hq : Q.Realizes q) :
    let B := fun j => Env.pi (fun _ : U => Env.atom I (Y j))
    (Γ.prod (base C B)).eval
      ((⊥ : Read C A).prod (noise986 C I Y h) ⊔ Q)
      (ProbeCalculus.Internal.grid p (fun _ => id)) =
    rawBill1009 C I Y h Γ.b
      (fun j => (q j).comap (fun z => (p j z.1,z.2))) Γ.A - Γ.price := by
  intro B
  have hq' := ((product987 C I Y h (A:=A) Read.realizes_bot).sup hq)
  have hy := assigns_base C B
  unfold Read.Realizes at hq'
  refine (hq' (hx.prod hy)).trans ?_
  rw [price_prod,price_base,add_zero]
  apply congrArg (· - Γ.price)
  unfold price rawBill1009
  apply Asymptotic.mk_congr
  filter_upwards [Γ.sep] with j hj
  have H := floorPower1166 I h hh (Γ.A j) hj
    ((q j).comap (fun z : T j × (U → Y j) => (p j z.1,z.2)))
  refine Eq.trans ?_ H
  simp only [more_b,prod_b,base_b,more_A,prod_A,base_A,B,
    Body.comap_add,Body.comap_zero,zero_add,Body.comap_sum,Body.comap_tap,Function.comp_def,id_eq,
    joined1008]
  congr 1
  ac_rfl

end

open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 8100000
set_option maxRecDepth 46000
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} {M : ScaledModel v κ}
    {X : M.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)}

open ProbeCalculus.Internal.Ctx

theorem finiteComap1166 {D E : Type} (L : PriceModel) (x : D → L.K) (e : E → D) (n : ℕ) :
    (finite991 L x n).comap e = finite991 L (x ∘ e) n := by
  apply ((generated991 L x n).comap e).unique
  have h : (fun i : Fin (n+1) => (x ^ i.val) ∘ e) = (fun i => (x ∘ e) ^ i.val) := by
    funext i z
    simp [Function.comp_def]
  rw [h]
  exact generated991 _ _ _

section
variable {U D : Type} [Fintype U] [Fintype D] (I : Sector)
    (Y : M.ι → Type) [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)] (h : U → ℝ)
    {T : M.ι → Type} [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {Γ : ProbeCalculus.Internal.Ctx M.series T} {p : ∀ j, T j → X j}

/-- Spectral 3704–28. Pass from the raw finite leg with the physical heights
to the full profile over a shifted assignment, retaining the independent
noise symbol factors. The change of noise tap charge is explicit. -/
theorem sensorPower1166 [WindowLaws M] (H : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hx : (Γ.shift (fun _ => up s)).Assigns A p) (hh : ∀ k, 0 ≤ h k + s)
    (d : D → ℝ) (hd : ∀ i, 0 < d i)
    (u : D → M.I → M.B) (hu : ∀ i, ∀ᶠ m in M.u, (M.lab m).av (u i m) = exp (-(d i/M.b m)))
    (x : D → ∀ j, X j × (U → Y j) → M.B)
    (hz : ∀ i, ∀ᶠ j in M.U, ((A j).prod (Env.pi (fun _ : U => Env.atom I (Y j)))).Typed I (x i j) ∧
        ∀ z, x i j z ∈ (M.lab j.1).S j.2) :
    let B := fun j => Env.pi (fun _ : U => Env.atom I (Y j))
    let R : Read M.series (fun j => (A j).prod (B j)) :=
      univ.sup fun i => (M.win I .id 0 (fun r => max 0 (H+s - d i / r))).read
        (fun j z => M.red j (x i j z))
    let q := fun j => ∑ i, (finite991 (M.series.lab j)
      (fun z : T j × (U → Y j) => u i j.1 * x i j (p j z.1,z.2))
      (last999 (M.b j.1))).atSite (up H)
    let Δ := Γ.shift (fun _ => up s)
    let N := noise986 M.series I Y (fun k => h k + s)
    (Δ.prod (base M.series B)).eval
      (N.right A ⊔ R) (ProbeCalculus.Internal.grid p (fun _ => id)) - N.cost =
    rawBill1009 M.series I Y h Γ.b q Γ.A - Γ.price - tapBill986 M.U I Y h := by
  intro B R q Δ N
  let b := fun j => ∑ i, (finite991 (M.series.lab j)
    (fun z => u i j.1 * x i j z) (last999 (M.b j.1))).atSite (up (H+s))
  have hr : R.Realizes b := by
    unfold R
    refine Read.realizes_finset_sup (b:=fun i j =>
      (finite991 (M.series.lab j) (fun z => u i j.1 * x i j z)
        (last999 (M.b j.1))).atSite (up (H+s))) ?_
    intro i _
    exact hingePower1166 I (H+s) (hd i) (u i) (hu i) (x i) (hz i)
  have he : (⊥ : Read M.series A).prod N = N.right A := by
    refine Read.ext fun W z ha => ?_
    rw [sees_prod,sees_bot,sees_right,and_iff_right ha, and_iff_right (assigns_prod.mp ha).1]
  have hb : (fun j => (b j).comap (fun z : T j × (U → Y j) => (p j z.1,z.2))) =
      (fun j => (q j).shift (up s)) := by
    funext j
    simp only [b,q,Body.comap_sum,Leg.comap_atSite,finiteComap1166,Body.sum_shift,
      Leg.shift_atSite,← up_add,Function.comp_def]
  rw [← he]
  erw [rawPower1166 I Y (fun k => h k + s) hx hh hr,hb]
  unfold N
  rw [noiseCost986 M.series I Y _ hh]
  exact drift1028 I Y h Γ q hs

end


theorem pullPower1166 {D : Type} [Fintype D] {n₀ : ℕ}
    {Z W : M.ι → Type} (e : ∀ j, W j → Z j)
    (x : Fin n₀ → D → ∀ j, Z j → M.B) (y : D → ∀ j, Z j → M.B)
    (B : Fin n₀ → M.I → Matrix D D M.B)
    (k : Fin (n₀+1)) (i : D) (j : M.ι) (w : W j) :
    raw983 (L:=M) (X:=W) (fun a d t z => x a d t (e t z)) (fun d t z => y d t (e t z)) B k i j w =
      raw983 (L:=M) x y B k i j (e j w) := by
  induction k using Fin.reverseInduction generalizing i with
  | last => rw [raw983,raw983,Fin.reverseInduction_last,Fin.reverseInduction_last]
  | cast k ih =>
    rw [raw983,raw983,Fin.reverseInduction_castSucc,Fin.reverseInduction_castSucc]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => congrArg (_ * ·) (ih a))

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
  {t : ℕ} {T : Fin t → Test1162 K} (c : Cascade1162 T) (σ : F →+* M.B)
  {W : M.ι → Type} [∀ j, Finite (W j)] [∀ j, Nonempty (W j)]
  (Δ : ∀ m, ProbeCalculus.Internal.Ctx (M.lab m).series (fun j => W (m,j)))

/- The finite raw term in sensorPower1166, for the actual projected
recursion of sensor1162. Index packing uses the given precision slices. -/
omit [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] in
theorem actualPower1166 (S : ℝ) (P : Finset Nat.Primes)
    (p : ∀ j, W j → X j)
    (x : Fin c.n → Fin c.m → ∀ j, X j × (Fin (c.n+1) × Fin c.m → alphabet998 M P j) → M.B)
    (B : Fin c.n → M.I → Matrix (Fin c.m) (Fin c.m) M.B)
    (V : Fin c.m → M.I → M.B)
    (Γ : ProbeCalculus.Internal.Ctx M.series W)
    (hΓ : ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (M.lab m).series) (u:=M.u) Γ Δ) :
    let J := Fin (c.n+1) × Fin c.m
    let h := fun k : J => height961 (levels1162 c S) (clock967 (N:=c.n) (start1162 c S) S) k.1 k.2
    let y := fun i => letter998 (L:=M) (X:=X) P F σ J (Fin.last c.n,i) false
    let z := raw983 (L:=M) x y B
    let q := fun j => ∑ i, (finite991 (M.series.lab j)
      (fun a : W j × (J → alphabet998 M P j) => V i j.1 * z 0 i j (p j a.1,a.2))
      (last999 (M.b j.1))).atSite (up (S^2))
    let sen := sensor1162 c M σ S Δ P (fun k i j a => x k i j (p j a.1,a.2)) B V
    Asymptotic.mk M.U (fun j => sen j.1 j.2) =
      rawBill1009 M.series c.sector (alphabet998 M P) h Γ.b q Γ.A - Γ.price := by
  intro J h y z q sen
  let e := fun j (a : W j × (J → alphabet998 M P j)) => (p j a.1,a.2)
  have hz := pullPower1166 (M:=M) e x y B 0
  rw [← sensorPrice1037]
  apply Asymptotic.mk_congr
  refine M.eventually_iff.mpr (hΓ.mono fun m hm => .of_forall fun j => ?_)
  simp only [sen,sensor1162,sensor1037,price1037,(hm j).1,(hm j).2]
  have he : raw983 (L:=M) (X:=fun j => W j × (J → alphabet998 M P j)) (fun k i j a => x k i j (p j a.1,a.2))
      (fun i => letter998 (L:=M) (X:=W) P F σ J (Fin.last c.n,i) false) B 0 =
      fun i j a => z 0 i j (p j a.1,a.2) :=
    funext fun i => funext fun t => funext fun a => hz i t a
  simp only [he,q,J,h]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.floorPower1166
#print axioms Erdos366.Skeleton.Neutral.rawPower1166
#print axioms Erdos366.Skeleton.Neutral.finiteComap1166
#print axioms Erdos366.Skeleton.Neutral.sensorPower1166
#print axioms Erdos366.Skeleton.Neutral.pullPower1166
#print axioms Erdos366.Skeleton.Neutral.actualPower1166
