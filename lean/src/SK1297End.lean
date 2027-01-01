import SK1296End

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
open Erdos366.Noise
open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
variable {E K : Type} [Field E] [NumberField E] [Field K] [CharZero K] [IsAlgClosed K]
    {e : E →+* K} {A : Gauss.System e} (Z : Zoom A) (v : FinPlace E) (hv : A.Valid)
    {U : ℕ → Type} [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)]
    {Λ : Type} {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (I : Λ → Sector) (F : Λ → ℝ)
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ)
    (P : Finset Nat.Primes)
    {L : ℕ → Type} [∀ j, Field (L j)] (σ : ∀ j, L j →+* K)
    (f : ∀ j a, U j → Fin (N a) → D a → L j)
    (hf : ∀ j a s k i, IsIntegral ℤ (f j a s k i))
    (w : ∀ j : ℕ, P → L j)
    (hw : ∀ j (p : P), IsPrimitiveRoot (w j p) (gridSize j p.val - 1))
    (hsize : ∀ j, 0 < j → j^2 ≤ Nat.card (Space1149 (U j) D N P j))
    {J : Type} [Fintype J] {ι : J → Type} [∀ i, Fintype (ι i)]
    (R : ∀ j, Rig (L j) (Space1149 (U j) D N P j) ι)
    (q : ∀ i, ι i → ℝ) (J₀ : J → Sector) (l : J → ℝ)
    {C R₀ S ε β κ : ℝ}
set_option maxHeartbeats 6600000
set_option maxRecDepth 90000


variable
    (V : ∀ j, OAI.NumberTheory.ExtendedRiemannHypothesis.View Plane (Space1149 (U j) D N P j))
    (hV : ∀ j, (V j).Separates) (site : ℕ → J → Plane) (M : J → Prop)

include hv v hw hf in
theorem transfer1297 (hs : ∀ j (p : P), σ j (w j p) = Seed.root K p.val (index995 p.val j)) (hk : 0 < κ) (α : ℝ) (h : ∀ a, Fin (N a) → D a → ℝ)
    (hC : 0 ≤ C) (hc : C ≤ R₀) (hn : ∀ a, (N a:ℝ) + |F a| ≤ R₀)
    (hS : max 1 (2*C) < S) (ht : ∀ a, t a ≤ C*S)
    (hl : ∀ a i, 0 < freq a 0 i) (hl' : ∀ a (k : Fin (N a)) i, 0 ≤ freq a (k.val+1) i)
    (hi : ∀ a, 0 < (I a).mass) (he : 0 < ε) (hβ : 0 ≤ β) (hF : ∀ a, β ≤ F a)
    (hh : ∀ a k i, |h a k i - clock967 (t a) S k.castSucc| ≤ β)
    (hl₀ : ∀ i, M i → 0 < l i) (hq : ∀ i, M i → ∀ k, S^2*l i ≤ q i k)
    (ok : ∀ j : ℕ, 0 < j →
      ((mapped332 (R j) (σ j)).Typed J₀ ∧ ∀ i, M i →
        ∀ k, (V j).Has (up (-S) - (up (S^2) - site j i)) ((mapped332 (R j) (σ j)).coeff i k)) ∧ ∀ a i k,
      (mapped332 (R j) (σ j)).env.Typed (I a) (bare1170 N P σ f j a i k) ∧ (mapped332 (R j) (σ j)).env.Typed (I a) (noise1170 N P U D j a i k) ∧
      (V j).Has (up (clock967 (t a) S k - β)) (bare1170 N P σ f j a i k) ∧
      (V j).Has (up (height961 (h a) (clock967 (t a) S) k i)) (noise1170 N P U D j a i k)) :
    ∀ fi : ∀ j, Fintype (Space1149 (U j) D N P j),
    letI : ∀ j, Fintype (Space1149 (U j) D N P j) := fi
    let m := fun e : Σ a, D a => (I e.1).mass / freq e.1 0 e.2
    let mass := fun i => (J₀ i).mass / l i
    let trial := fun (n : ℕ) (hn : 0 < n) => extend197 (σ n)
      (joint1106 N (raw1172 (R n) n hn (hsize n hn) (V n) (hV n) (site n))
        (samples1143 (f n) (word1135 P n (w n))) (last999 n) (S^2)
        (integral1145 P n (w n) (hw n) (f n) (hf n)))
    let load := fun (n : ℕ) δ => load1107 N (last999 n) freq t S n
      (weights1172 q M mass (α+1/2) n δ (Space1149 (U n) D N P n)) (fun _ => 1) α δ
    let full := fun (n : ℕ) =>
      fee1076 (D:=D) (N:=N) (J:=Var (Space1149 (U n) D N P n) ι) (payment1128 (n:=last999 n) (fun _ _ _ => 1) α n) +
        addFee1158 (D:=D) (N:=N) (n:=last999 n) (auxPay1173 (ι:=ι) M mass (α+1/2) n (Space1149 (U n) D N P n))
    ∀ η : ℝ, 0 < η → ∀ᶠ j in Z.U,
      let T := trial (Z.b j) (Z.b_pos j)
      let y := load (Z.b j) ε
      κ/ε * (T.price A.arena A.cold (y + (-ε) • full (Z.b j)) - T.price A.arena A.cold y) ≤
        κ * ((∑ i, if M i then cost1082 1 (mass i) (α+1/2) S else 0) + ∑ i, cost1082 R₀ (m i) (α + log (m i)/2) S) + η := by
  let base : ∀ j, Fintype (Space1149 (U j) D N P j) := fun _ => inferInstance
  intro fi
  have heq : fi = base := Subsingleton.elim _ _
  subst fi
  exact prescribed1295 Z v hv N I F freq t P σ f hf w hw hsize R q J₀ l V hV site M hs hk α h hC hc hn hS ht hl hl' hi he hβ hF hh hl₀ hq ok

end

open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (U : ∀ i, Win K (signal1256 Q i))
    (b : ℕ) (w : P₀ → F) (e : K →+* F)
open Gauss PowerPrice Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators


variable (S c off : ℝ)
open Erdos366.Chain Erdos366.Head Erdos366.Sim

open Degree
attribute [local instance] Roots1292.field Roots1292.nf Roots1292.gal Degree.penaltyTheory
set_option maxHeartbeats 850000
variable {m : ℕ} (G : ∀ j, Roots1292 K P₀ m j)
  (Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q))
  (he : ∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j))
  (hc : ∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι)

variable (hne : Nonempty (Ordinary1178 Q) ∨ Nonempty (Fin Q.k)) [Nonempty P₀]

def trial1297 (β : ℝ) (j : ℕ) (hj : 0 < j) :=
  let T := sumTrial1296 Q pp P₀ U S off G Y β j hj
    (size1281 Q pp P₀ U j (Classical.arbitrary P₀) hne)
    (separated1296 Q pp P₀ U S off β j)
  let r := samples1143 (D:=col1276 Q) (N:=levels1276 Q)
    (lift1280 Q pp P₀ U j (G j).ι) (word1135 P₀ j (G j).w)
  let hr := integral1145 (D:=col1276 Q) (N:=levels1276 Q) P₀ j (G j).w (G j).hw
    (lift1280 Q pp P₀ U j (G j).ι) (allIntegral1296 Q pp P₀ U G j)
  extend197 (G j).σ (joint1106 (levels1276 Q) T r (last999 j) (S^2) hr)

def modes1297 (s : Ordinary1178 Q) := mode1178 Q s = true
def mass1297 (s : Ordinary1178 Q) := (U s).cut.I.mass / (band1178 Q s).lo
def head1297 (s : Σ i, col1276 Q i) :=
  (Q.c s.1).sector.mass / freq1186 (Q.c s.1) 0 s.2

def base1297 (α δ ε : ℝ) (j : ℕ) :=
  load1107 (D:=col1276 Q) (levels1276 Q) (last999 j)
    (fun u => freq1186 (Q.c u)) (fun u => start1162 (Q.c u) S) S j
    (weights1172 (initial1263 Q δ S) (modes1297 Q) (mass1297 Q U) (α+1/2) j ε
      (bundle1279 Q pp P₀ U j)) (fun _ => 1) α ε

def remove1297 (α : ℝ) (j : ℕ) :=
  fee1076 (D:=col1276 Q) (N:=levels1276 Q) (J:=vars1291 Q pp P₀ U j)
    (payment1128 (n:=last999 j) (fun _ _ _ => 1) α j) +
  addFee1158 (D:=col1276 Q) (N:=levels1276 Q) (n:=last999 j)
    (auxPay1173 (ι:=coords1262 Q) (modes1297 Q) (mass1297 Q U)
      (α+1/2) j (bundle1279 Q pp P₀ U j))

def error1297 (α R₀ : ℝ) :=
  (∑ i, if modes1297 Q i then cost1082 1 (mass1297 Q U i) (α+1/2) S else 0) +
    ∑ i, cost1082 R₀ (head1297 Q i) (α + log (head1297 Q i)/2) S

variable {sys : Gauss.System (algebraMap K (AlgebraicClosure K))}
    (Z : Zoom sys) (v₀ : FinPlace K)


include v₀ in
theorem penalty1297 (hv : sys.Valid) (hle : ∀ i, (given1256 Q i).cut.I ≤ (U i).cut.I)
    {κ : ℝ} (hk : 0 < κ) :
    ∃ β C R₀ : ℝ, 0 ≤ β ∧ -a ≤ β ∧ 0 ≤ C ∧ C ≤ R₀ ∧
    ∀ᶠ S : ℝ in atTop, (∀ i, start1162 (Q.c i) S ≤ C*S) ∧
    ∀ {m : ℕ} (G : ∀ j, Roots1292 K P₀ m j)
      (Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q)),
    (∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j)) →
    (∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι) →
    ∀ (off α δ ε : ℝ), 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ j in Z.U,
      let T := trial1297 Q pp P₀ U S off G Y hne β (Z.b j) (Z.b_pos j)
      let y := base1297 Q pp P₀ U S α δ ε (Z.b j)
      κ/ε * (T.price sys.arena sys.cold (y + (-ε) • remove1297 Q pp P₀ U α (Z.b j)) -
        T.price sys.arena sys.cold y) ≤ κ * error1297 Q U S α R₀ + η := by
  obtain ⟨β,C,R₀,hβ,ha,hC,hr,hn,hf⟩ := fixed1293 Q a
  refine ⟨β,C,R₀,hβ,ha,hC,hr,?_⟩
  filter_upwards [hf,installed1280 Q pp P₀ U hle] with S h hV
  obtain ⟨hS,ht,hh,hq⟩ := h
  refine ⟨ht,?_⟩
  intro m G Y he hc off α δ ε hε
  have ok := (hV off β ha (fun j => (G j).w) (fun j => (G j).ι)
    (fun j => (G j).σ) Y hc he).2.2
  have : ∀ j, Nonempty (letters996 P₀ j) :=
    fun _ => ⟨fun _ => ⟨0,zero_lt_one.trans (Seed.one_lt_q ..)⟩⟩
  have hh₁ := transfer1297 Z v₀ hv (U:=orig1270 Q pp P₀ U) (D:=col1276 Q)
    (levels1276 Q) (fun u => (Q.c u).sector) (fun _ => β)
    (fun u => freq1186 (Q.c u)) (fun u => start1162 (Q.c u) S) P₀
    (fun j => (G j).σ) (fun j => lift1280 Q pp P₀ U j (G j).ι) (allIntegral1296 Q pp P₀ U G)
    (fun j => (G j).w) (fun j => (G j).hw) (fun j _ => size1281 Q pp P₀ U j (Classical.arbitrary P₀) hne)
    Y (initial1263 Q δ S) (fun i => (U i).cut.I) (fun i => (band1178 Q i).lo)
    (fun j => installedView1278 Q pp U (letters996 P₀ j) S off β) (separated1296 Q pp P₀ U S off β)
    (fun _ => position1275 Q (a:=a) S 0) (modes1297 Q)
    (fun j => (G j).matchRoot) hk α (fun u => levels1162 (Q.c u) S)
    hC hr hn hS ht (fun u => positive1186 (Q.c u) 0)
    (fun u k i => (positive1186 (Q.c u) k.succ i).le) (fun _ => Sector.mass_pos _)
    hε hβ (fun _ => le_rfl) hh (fun i _ => (band1178 Q i).pos) (hq δ) ok
    (fun j => (inferInstance : Fintype (bundle1279 Q pp P₀ U j)))
  exact hh₁


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.transfer1297
#print axioms Erdos366.Skeleton.Neutral.trial1297
#print axioms Erdos366.Skeleton.Neutral.modes1297
#print axioms Erdos366.Skeleton.Neutral.mass1297
#print axioms Erdos366.Skeleton.Neutral.head1297
#print axioms Erdos366.Skeleton.Neutral.base1297
#print axioms Erdos366.Skeleton.Neutral.remove1297
#print axioms Erdos366.Skeleton.Neutral.error1297
#print axioms Erdos366.Skeleton.Neutral.penalty1297
