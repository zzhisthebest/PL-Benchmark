"""Offline correspondence audit against case 047 of the released benchmark."""
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copytree
from subprocess import run
import re
import sys

here = Path(__file__).resolve().parent
repo = here.parents[2]
orig = next((repo / "Benchmarks/rocq").glob("047__*"))
variant = repo / "Benchmarks/binding-encodings/hoas" / orig.name
src = orig / "input/theories/lambda_sec"
dst = variant / "input/theories/lambda_sec"
lang = (src / "lang.v").read_text()
typ = (src / "typing.v").read_text()
newlang = (dst / "lang.v").read_text()
binding = (dst / "binding.v").read_text()
target = (orig / "input/Task.v").read_text()
check = str(here.parent / "check_project.py")


def part(text, start, stop):
    return text[text.index(start):text.index(stop, text.index(start))]


def equal(a, b, label):
    if a.split() != b.split():
        raise ValueError(label)


# The private positive syntax and every original binding annotation must be
# verbatim. The context fields of If do *not* bind term variables: they are
# inserted directly into If by the original fill_item.
equal(part(lang, "Inductive expr", "Inductive val"),
      part(binding, "Inductive expr", "Lemma subst_pointwise_id"), "raw syntax or Autosubst")
equal(part(lang, "Inductive binop", "Inductive expr"), part(binding,"Inductive binop","(* The body"), "operators and locations")
value = part(lang, "Inductive val", "Fixpoint of_val").replace("Inductive val :=", "Inductive value (E B:Type) : Type :=")
value = re.sub(r"\bval\b", "(value E B)", value).replace("LamV (e : expr)", "LamV (e : B)", 1).replace("e : expr", "e : E")
equal(value, part(binding,"Inductive value", "Arguments UnitV"), "values")
equal(part(lang, "Fixpoint of_val", "Fixpoint to_val"), part(newlang, "Fixpoint of_val","Inductive ectx_item"), "embedding values and evaluating binary operators")
val_fn = part(binding, "Fixpoint to_val", "Definition pack")
equal(part(lang, "Fixpoint to_val","Inductive ectx_item"),
      val_fn.replace("option (value expr binder)", "option val").replace("| R.", "| "), "to_val")
ctx = part(newlang,"Inductive ectx_item","Inductive head_step")
ctx = ctx.replace("LetInCtx (e2 : binder)", "LetInCtx (e2 : expr)").replace("IfCtx (e1 e2 : expr)", "IfCtx (e1 : {bind expr}) (e2 : {bind expr})").replace("CaseCtx (e1 e2 : binder)", "CaseCtx (e1 : {bind expr}) (e2 : {bind expr})").replace("UnpackCtx (e : binder)", "UnpackCtx (e : expr)")
equal(part(lang,"Inductive ectx_item","Inductive head_step"),ctx,"evaluation contexts, fill and store")
equal(part(typ,"Section lambda_sec_typing","Inductive typed"),part((dst/"typing.v").read_text(),"Section lambda_sec_typing","Inductive typed"),"subtyping and labels")
equal(target, (variant/"input/Task.v").read_text().replace("(e : binder)", "(e : expr)").replace("⊢ₜ inspect e :", "⊢ₜ e :").replace("apply_body e (# v1)", "e.[# v1/]").replace("apply_body e (# v2)", "e.[# v2/]"),"target")
for f in ("card.md","input/theories/prelude/base.v","input/theories/lambda_sec/types.v","input/theories/lambda_sec/lattice.v"):
    assert (orig/f).read_bytes() == (variant/f).read_bytes(), f

run([sys.executable, check, str(variant), str(here/"hoas.v")], check=True)
with TemporaryDirectory(prefix="sec-hoas-audit-") as tmp:
    audit = Path(tmp)/"hoas"/orig.name
    copytree(variant, audit)
    bp = audit/"input/theories/lambda_sec/binding.v"
    bp.write_text(binding.replace("Module Export Syntax : Interface.", "Module Export Syntax <: Interface."))
    # Compile the actual rules twice on the same syntax. Only the private
    # representation is revealed in this audit copy. Neither set of derivations
    # nor a proof of the target is present in the problem given to agents.
    orig_t = part(typ, "Inductive typed", "End lambda_sec_typing.")
    orig_h = part(lang, "Inductive head_step", "(* The Iris")
    orig_p = part(lang, "Inductive prim_step", "Notation pstep")
    # A pair of inductions below checks *both* directions of all inference
    # rules, with the original constructor on one side and its namesake on the other.
    code = """From logrel_ifc.lambda_sec Require Import typing.
Module R := Syntax.R.
Module Official.
Import R.
Section Types.
Context `{SecurityLattice label}.
""" + orig_t + "\nEnd Types.\n" + orig_h + "\n" + orig_p + "\nEnd Official.\n"
    code += """Lemma head_agrees e s k e' s' es :
 head_step e s k e' s' es <-> Official.head_step e s k e' s' es.
Proof. split; intro D; destruct D.
"""
    hs = re.findall(r"^  \| (\w+)", orig_h, re.M)
    for prefix in ("Official.", ""):
        code += "".join(f"- apply {prefix}{n}; assumption.\n" if n not in ("BetaS","LetInBetaS","SeqBetaS","Proj1S","Proj2S","CaseLS","CaseRS","UnpackPackS","UnfoldFoldS") else f"- eapply {prefix}{n}; eassumption.\n" for n in hs)
    code += """Qed.
Lemma prim_agrees e s k e' s' es :
 prim_step e s k e' s' es <-> Official.prim_step e s k e' s' es.
Proof. split; intro D; destruct D; [eapply Official.Ectx_step|eapply Ectx_step];
  try eassumption; apply head_agrees; assumption. Qed.
Definition original_step (p q:expr * state) :=
  Official.prim_step (fst p) (snd p) [] (fst q) (snd q) [].
Lemma executions_agree p q : rtc pstep p q <-> rtc original_step p q.
Proof.
  split; intro D; induction D; [constructor| |constructor|];
    eapply rtc_l; [apply prim_agrees; exact H | exact IHD | apply prim_agrees; exact H | exact IHD].
Qed.
Section CompareTyping.
Context `{SecurityLattice label}.
Lemma typing_agrees G pc e T : typed G pc e T <-> Official.typed G pc e T.
Proof. split; intro D; induction D.
"""
    ts = re.findall(r"^  \| (\w+)",orig_t,re.M)
    for prefix in ("Official.",""):
        for n in ts:
            code += f"- repeat rewrite Syntax.inspect_raw in *. eapply {prefix}{n}; repeat rewrite Syntax.inspect_raw; eassumption.\n"
    code += """Qed.
End CompareTyping.
Lemma all_inputs (raw:R.expr) : exists b:binder, inspect b=raw /\\
  forall v:expr, apply_body b v = @subst _ R.Subst_expr (v .: R.Var) raw.
Proof. exists raw; split; [apply Syntax.inspect_raw|reflexivity]. Qed.
Lemma no_extra_inputs (b:binder) : exists raw:R.expr, inspect b=raw /\\
  forall v:expr, apply_body b v = @subst _ R.Subst_expr (v .: R.Var) raw.
Proof. exists b; split; [apply Syntax.inspect_raw|reflexivity]. Qed.
Print Assumptions head_agrees.
Print Assumptions prim_agrees.
Print Assumptions executions_agree.
Print Assumptions typing_agrees.
Print Assumptions all_inputs.
Print Assumptions no_extra_inputs.
"""
    def claim(statement, name):
        text = part(statement, "Theorem soundness_tini", "End soundness.").strip()
        return text.replace("Theorem soundness_tini ", "Definition " + name + " : Prop := forall ").replace("ℓ ℓ' :", "ℓ ℓ',")

    code += """Section Claims.
Context `{SecurityLattice label}.
Import R.
Local Notation "Γ # pc ⊢ᵒ e : τ" := (Official.typed Γ pc e τ) (at level 74, e, τ at next level).
"""
    code += claim(target, "paper_claim").replace("⊢ₜ", "⊢ᵒ").replace("rtc pstep","rtc original_step") + "\n"
    code += claim((variant/"input/Task.v").read_text(),"hoas_claim") + "\n"
    code += """Lemma same_obligation : paper_claim <-> hoas_claim.
Proof.
  split; intros D e v1 v2 w1 w2 l h Secret Low T V1 V2 [[s1 E1] [s2 E2]];
    eapply (D e v1 v2 w1 w2 l h); try eassumption;
    repeat rewrite Syntax.inspect_raw in *;
    first [apply typing_agrees; assumption |
           split; [exists s1 | exists s2]; apply executions_agree; assumption].
Qed.
End Claims.
Print Assumptions same_obligation.
"""
    proof = Path(tmp)/"Audit.v"
    proof.write_text(code)
    run([sys.executable,check,str(audit),str(proof)],check=True)
