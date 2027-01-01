import SK1162Product
import SK1050End
import SK1089End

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


open Real Finset Sensor ScaledModel Gauss
attribute [local instance] Cone.costs Test1162.fx Test1162.nx
set_option maxRecDepth 85000
set_option maxHeartbeats 16000000
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {e : E →+* F} {S₀ : Gauss.System e} (Z : Gauss.Zoom S₀)
    {t : ℕ} {T : Fin t → Test1162 E} (c : Cascade1162 T)

/-- The whole conditional support (3668–72), not only the sequences
selected by the outer thermal mean. -/
def warm1162 (v : FinPlace E) {κ : ℝ} (hk : 0 < κ)
    (z : ∀ j, S₀.Ω v (κ / (Z.b j : ℝ))) : ScaledModel v κ :=
  ScaledModel.ofPrices v κ (S₀.arena.emb.comp e) S₀.hasQbar Z.U
    (fun j => S₀.lab (z j)) (fun j => Z.b j) (fun j => κ / Z.b j)
    Z.b_pos_real (fun j => div_pos hk (Z.b_pos_real j)) Z.tendsto_b_real
    (by simp only [Z.thermal_bt]; exact tendsto_const_nhds) (fun _ => Z.thermal_bt κ)
    (fun j => S₀.av_base (div_pos hk (Z.b_pos_real j)) (z j))

def localScope1162 (v : FinPlace E) (κ : ℝ)
    (P : ∀ {r : ℝ} (L : ScaledModel v r), (F →+* L.B) → (ℝ → ℕ → L.B) → Prop) : Prop :=
  P (Z.coldLab v) S₀.arena.emb S₀.arena.var ∧
  ∀ (hk : 0 < κ) z, P (warm1162 Z v hk z) S₀.arena.emb S₀.arena.var

def start1162 (S : ℝ) : ℝ := -((T (c.page ⟨0,c.hn⟩)).level : ℝ) * S

def levels1162 (S : ℝ) (j : Fin c.n) (i : Fin c.m) :=
  clock967 (start1162 c S) S j.castSucc + (T (c.page j)).h (c.col j i)

def signal1162 (e' : E →+* F) (j : Fin c.n) (i : Fin c.m) (s : ∀ u, (T u).X) :=
  e' (arg1162 (T (c.page j)) (c.col j i) (s (c.page j)))

variable {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ)
    (σ : F →+* L.B) (S : ℝ)
    {U : L.ι → Type} [∀ j, Finite (U j)] [∀ j, Nonempty (U j)]
    (Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun j => U (m,j)))
    (projection : ∀ j, U j → ∀ u, (T u).X)

/-- Extending the translated tap bodies. The ambient variables U never
include the fresh (edge, column) factor, which is introduced by sensor1037. -/
def extends1162 (T' : Fin t → Test1162 E)
    (p : ∀ j, U j → ∀ u, (T' u).X) : Prop :=
  ∀ᶠ m in L.u, ∀ᶠ j in LocalModel.U L.B,
    ((Δ m).A j).Local (Env.pi (fun u => env1162 (T' u))) (p (m,j)) ∧
    ∃ b, (Δ m).b j =
      (∑ u, (((T' u).body.map fun a =>
        Body.tap ((L.lab m).series.lab j) (a.1 - up (((T' u).level : ℝ)*S))
          (fun x => a.2 (p (m,j) x u))).sum)) + b

/-- Pull the original windows through the projection of the ambient
assignment. The auxiliary floor is sent sufficiently far down. -/
def windows1162 (e' : E →+* F) (a : ℝ) (m : L.I) :=
  let g := signal1162 c e'
  let A := fun _ : L.ι => Env.atom c.sector (values1035 g)
  let p := actual1035 g projection
  let proj := fun _ : L.ι => (id : values1035 g → values1035 g)
  let W := layers1042 (L:=L) c.sector A σ proj c.edge
    (fun k i => levels1162 c S k i - a)
    (fun k i (x : values1035 g) => x.val (k,i)) m
  window1037 ((Δ m).shift (fun _ => up (-a))) W (fun j => p (m,j))

def deduct1162 (P : Finset Nat.Primes) (m : L.I) :=
  let H := S^2
  let a := clock967 (N:=c.n) (start1162 c S) S
  let h := fun k i => height961 (levels1162 c S) a k i
  let d := drop967 (N:=c.n) (start1162 c S) S H
  baseline1038 L c.sector P (fun z : Fin (c.n+1) × Fin c.m => h z.1 z.2)
    (fun i => baseline952 H (fun k => h k i) (fun k => d k * c.edge k i)) m

/-- 3566–81. All k with 0 ≤ k < b², with the two ones distinct.
x is the input at a node and M passes from that node to the next. -/
def sensor1162 (P : Finset Nat.Primes)
    (x : Fin c.n → Fin c.m → ∀ j, U j × (Fin (c.n+1) × Fin c.m → alphabet998 L P j) → L.B)
    (M : Fin c.n → L.I → Matrix (Fin c.m) (Fin c.m) L.B)
    (V : Fin c.m → L.I → L.B) (m : L.I) :=
  let Y := Fin (c.n+1) × Fin c.m
  let a := clock967 (N:=c.n) (start1162 c S) S
  let h := fun z : Y => height961 (levels1162 c S) a z.1 z.2
  let n₀ := fun i => letter998 (L:=L) (X:=U) P F σ Y (Fin.last c.n, i) false
  let z := raw983 (L:=L) x n₀ M
  let q := fun j => ∑ i, (finite991 (L.series.lab (m,j))
    (fun s => V i m * z 0 i (m,j) s) (last999 (L.b m))).atSite (up (S^2))
  sensor1037 c.sector (fun j => alphabet998 L P (m,j)) h (Δ m) q

/-- Both increments are taken after precision and before the b-limit.
The small remainder may depend on the context and fixed S. -/
def compare1162 (P : Finset Nat.Primes) (U : Ultrafilter L.I)
    (s w : L.I → LocalModel.ι L.B → ℝ) (f : ℝ → ℝ) (C : ℝ) : Prop :=
  let u := LocalModel.U L.B
  (∀ᶠ m in U, Tendsto (s m) u (𝓝 (real1046 u (s m))) ∧
    Tendsto (w m) u (𝓝 (real1046 u (w m)))) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in U,
    f (real1046 u (s m) - deduct1162 c L S P m - real1046 u (w m)) ≤ C/S + ε

/-- Spectral 5.5, lem:A2. All columns, independent new noises.
The edge indeterminates have arbitrary distinct labels. -/
def spectral55 (κ₀ : ℝ) (pr : Finset Nat.Primes) : Prop :=
  0 < κ₀ → pr.Nonempty →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in atTop,
  ∀ w : FinPlace E, w.resPrime ∈ pr →
    localScope1162 Z w κ₀ (fun {r} (M : ScaledModel w r) ι V =>
      ∀ (U : M.ι → Type) [∀ j, Finite (U j)] [∀ j, Nonempty (U j)]
        (Δ : ∀ m, ProbeCalculus.Internal.Ctx (M.lab m).series (fun j => U (m,j)))
        (p : ∀ j, U j → ∀ u, (T u).X), extends1162 M s Δ T p →
      ∀ (lab : Fin (c.n+1) × Fin c.m → ℕ), Function.Injective lab →
      let d := drop967 (N:=c.n) (start1162 c s) s (s^2)
      let v' := fun k i (m : M.I) => V (d k * c.edge k i / M.b m) (lab (k,i))
      let A := fun (k : Fin c.n) (m : M.I) => Matrix.diagonal (fun i => v' k.succ i m)
      let Y := Fin (c.n+1) × Fin c.m
      let x := fun k i j (z : U j × (Y → alphabet998 M pr j)) =>
        ι (signal1162 c e k i (p j z.1)) +
          letter998 (L:=M) (X:=U) pr F ι Y (k.castSucc,i) false j z
      let sen := sensor1162 c M ι s Δ pr x A (v' 0)
      ∀ᶠ a : ℝ in atBot, compare1162 c M s pr M.u sen
        (windows1162 c M ι s Δ p e a) (fun z => |z|) C)

/-- The two alphabets cannot be identified literally. A single finite
scale witnesses the type mismatch, not a failure of the asymptotic bound. -/
theorem alphabet55 (p : Nat.Primes) :
    Nat.card (Seed 1) = 1 ∧ 1 < Nat.card (letters996 {p} 1) := by
  have he : IsEmpty (Seed.Index 1) := by
    refine ⟨fun x => ?_⟩
    have h := x.property
    have hp := x.val.property.one_lt
    have hc : Seed.cutoff 1 = 1 := by simp [Seed.cutoff]
    exact (not_lt_of_ge hp.le) (lt_of_lt_of_eq h hc)
  constructor
  · unfold Seed
    exact Nat.card_unique
  · rw [card996]
    simpa [size995] using Seed.one_lt_q p (index995 p 1)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.warm1162
#print axioms Erdos366.Skeleton.Neutral.localScope1162
#print axioms Erdos366.Skeleton.Neutral.start1162
#print axioms Erdos366.Skeleton.Neutral.levels1162
#print axioms Erdos366.Skeleton.Neutral.signal1162
#print axioms Erdos366.Skeleton.Neutral.extends1162
#print axioms Erdos366.Skeleton.Neutral.windows1162
#print axioms Erdos366.Skeleton.Neutral.deduct1162
#print axioms Erdos366.Skeleton.Neutral.sensor1162
#print axioms Erdos366.Skeleton.Neutral.compare1162
#print axioms Erdos366.Skeleton.Neutral.spectral55
#print axioms Erdos366.Skeleton.Neutral.alphabet55
