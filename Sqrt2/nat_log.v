(* This program is free software; you can redistribute it and/or      *)
(* modify it under the terms of the GNU Lesser General Public License *)
(* as published by the Free Software Foundation; either version 2.1   *)
(* of the License, or (at your option) any later version.             *)
(*                                                                    *)
(* This program is distributed in the hope that it will be useful,    *)
(* but WITHOUT ANY WARRANTY; without even the implied warranty of     *)
(* MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the      *)
(* GNU General Public License for more details.                       *)
(*                                                                    *)
(* You should have received a copy of the GNU Lesser General Public   *)
(* License along with this program; if not, write to the Free         *)
(* Software Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA *)
(* 02110-1301 USA                                                     *)


Require Import ZArith.
Require Import Lia.

Fixpoint log_inf (p : positive) : Z :=
  match p with
  | xH => 0
  | xO q => Z.succ (log_inf q)
  | xI q => Z.succ (log_inf q)
  end.

Fixpoint log_sup (p : positive) : Z :=
  match p with
  | xH => 0
  | xO q => Z.succ (log_sup q)
  | xI q => Z.succ (Z.succ (log_inf q))
  end.

Local Open Scope Z_scope.

Fixpoint nat_log_inf (p : positive) : nat :=
  match p with
  | xH => 0 (* 1 *)
  | xO q => S (nat_log_inf q) (* 2n *)
  | xI q => S (nat_log_inf q) (* 2n+1 *)
  end.

Fixpoint nat_log_sup (p : positive) : nat :=
  match p with
  | xH => 0 (* 1 *)
  | xO n => S (nat_log_sup n) (* 2n *)
  | xI n => S (S (nat_log_inf n)) (* 2n+1 *)
  end.

Lemma log_inf_log_inf :
 forall p : positive, Z_of_nat (nat_log_inf p) = log_inf p.
simple induction p; auto.
intros; simpl (nat_log_inf (xI p0)) in |- *; simpl (log_inf (xI p0)) in |- *.
rewrite <- H; apply Znat.inj_S.
intros; simpl (nat_log_inf (xO p0)) in |- *; simpl (log_inf (xO p0)) in |- *.
rewrite <- H; apply Znat.inj_S.
Qed.

Lemma log_sup_log_sup :
 forall p : positive, Z_of_nat (nat_log_sup p) = log_sup p.
simple induction p; auto.
intros; simpl (nat_log_sup (xI p0)) in |- *; simpl (log_sup (xI p0)) in |- *.
rewrite <- log_inf_log_inf; do 2 rewrite Znat.inj_S; auto.
intros; simpl (nat_log_sup (xO p0)) in |- *; simpl (log_sup (xO p0)) in |- *.
rewrite <- H; apply Znat.inj_S.
Qed.

Lemma log_inf_log2 :
 forall p : positive, log_inf p = Z.log2 (Zpos p).
Proof.
  induction p; simpl.
  - change (Z.succ (log_inf p) = Z.log2 (2 * (Zpos p) + 1)).
    rewrite Z.log2_succ_double by lia. rewrite <- IHp. lia.
  - change (Z.succ (log_inf p) = Z.log2 (2 * (Zpos p))).
    rewrite Z.log2_double by lia. rewrite <- IHp. lia.
  - reflexivity.
Qed.

Lemma log_sup_log2_up :
 forall p : positive, log_sup p = Z.log2_up (Zpos p).
Proof.
  induction p; simpl.
  - change (Z.succ (Z.succ (log_inf p)) = Z.log2_up (2 * (Zpos p) + 1)).
    rewrite Z.log2_up_succ_double by lia. rewrite <- log_inf_log2. lia.
  - change (Z.succ (log_sup p) = Z.log2_up (2 * (Zpos p))).
    rewrite Z.log2_up_double by lia. rewrite <- IHp. lia.
  - reflexivity.
Qed.

Lemma log_sup_correct2 :
 forall p : positive,
   two_p (Z.pred (log_sup p)) < Zpos p <= two_p (log_sup p).
Proof.
  intro p.
  rewrite !two_p_correct, log_sup_log2_up.
  destruct p.
  - apply Z.log2_up_spec; lia.
  - apply Z.log2_up_spec; lia.
  - compute; split; [reflexivity | discriminate].
Qed.
