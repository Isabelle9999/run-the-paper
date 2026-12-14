import json

import jsonschema
import pytest
from pydantic import ValidationError

from rtp import contract

H = "0" * 64


def spec() -> contract.Spec:
    return contract.Spec(
        schemaVersion=contract.SCHEMA_VERSION,
        id="rtp:grpo",
        family="grpo",
        title="Group relative policy optimization",
        papers=[contract.PaperRef(title="paper", url="https://example.org/paper", version="v1")],
        versions=contract.Versions(lean="v4.34.0", torchlean="0", floatlib="0", rtp="0.1.0"),
        signature=contract.Signature(
            inputs=[contract.Port(name="logp", shape=["g", "t"], role="input")],
            parameters=[],
            outputs=[contract.Port(name="loss", shape=[], role="output")],
        ),
        variants=[
            contract.Variant(
                id="rtp:grpo:v:lengthNorm",
                options=["token", "none"],
                default="token",
                reason="ambiguous",
            )
        ],
        clauses=[
            contract.Clause(
                id="rtp:grpo:c1",
                kind="equation",
                text="the loss is the token mean",
                source=contract.Source(locator="eq 4", quoteHash=H),
                evidence="ambiguous",
                lean="grpoLoss",
                variants=["rtp:grpo:v:lengthNorm"],
            )
        ],
        properties=[
            contract.Property(
                id="rtp:grpo:p1", statement="loss is finite", status="stated", axioms=[], lean=None
            )
        ],
        lean=contract.LeanRef(module="RunThePaper.Spec.GRPO", declaration="grpoLoss", axioms=[]),
    )


def test_spec_round_trips_through_json() -> None:
    s = spec()
    assert contract.Spec.model_validate_json(s.model_dump_json()) == s


def test_a_spec_without_a_source_hashes_as_written() -> None:
    s = spec()
    assert s.lean.source is None
    assert "source" not in s.model_dump(mode="json")["lean"]
    s.lean.source = "a" * 64
    assert contract.Spec.model_validate_json(s.model_dump_json()) == s
    with pytest.raises(ValidationError):
        contract.LeanRef(module="M", declaration="d", axioms=[], source="A" * 64)


def test_floats_are_rejected_everywhere() -> None:
    with pytest.raises(ValidationError):
        contract.Tensor.model_validate({"shape": [1], "data": [0.5]})
    with pytest.raises(ValidationError):
        contract.Tensor.model_validate({"shape": [1], "data": ["0.5"]})
    assert contract.Tensor(shape=[2], data=["1/2", "-3"]).data == ["1/2", "-3"]


def test_rationals_are_in_lowest_terms() -> None:
    assert contract.Tensor(shape=[3], data=["0", "-1/2", "7"]).data == ["0", "-1/2", "7"]
    for bad in ["-0", "2/4", "3/1", "0/5"]:
        with pytest.raises(ValidationError, match="lowest terms"):
            contract.Tensor(shape=[1], data=[bad])


def test_tensor_data_must_fill_shape() -> None:
    for data in [["1"], ["1"] * 7]:
        with pytest.raises(ValidationError, match="needs 6 entries"):
            contract.Tensor(shape=[2, 3], data=data)


def test_validation_is_strict() -> None:
    for seed in [5.0, "5", True]:
        with pytest.raises(ValidationError):
            contract.Generator.model_validate({"grid": "g", "singular": [], "seed": seed})
    with pytest.raises(ValidationError):
        contract.Tensor.model_validate({"shape": ["2"], "data": ["1", "1"]})
    with pytest.raises(ValidationError):
        contract.PaperRef.model_validate({"title": 1, "url": "u", "version": "v"})


def test_rationals_have_at_most_4300_digits_in_the_models_and_the_schemas() -> None:
    longest = "1" + "0" * 4299 + "/" + "3" * 4300  # coprime
    contract.Tensor(shape=[1], data=[longest])
    exported("vectors").validate(vectors(data=longest))
    for bad in ["9" * 4301, "1/" + "7" * 4301]:
        with pytest.raises(ValidationError, match="should match pattern"):
            contract.Tensor(shape=[1], data=[bad])
        with pytest.raises(jsonschema.ValidationError):
            exported("vectors").validate(vectors(data=bad))


def test_enclosure_bounds_are_ordered_rationals() -> None:
    contract.Enclosure(shape=[1], lo=["1/3"], hi=["1/2"])
    contract.Enclosure(shape=[1], lo=["1/3"], hi=["1/3"])  # an exact value
    with pytest.raises(ValidationError, match="empty"):
        contract.Enclosure(shape=[1], lo=["1/2"], hi=["1/3"])


def test_enclosure_bounds_fill_the_shape() -> None:
    for lo, hi in [
        (["0"], ["0", "1"]),
        (["0", "1", "2"], ["0", "1"]),
        (["0", "1"], ["1"]),
        (["0", "1"], ["0", "1", "2"]),
    ]:
        with pytest.raises(ValidationError, match="needs 2 bounds"):
            contract.Enclosure(shape=[2], lo=lo, hi=hi)


def test_part_ids_belong_to_the_spec() -> None:
    bad = spec().model_dump()
    bad["clauses"][0]["id"] = "rtp:other:c1"
    with pytest.raises(ValidationError, match="does not belong"):
        contract.Spec.model_validate(bad)


def test_clause_variants_must_resolve() -> None:
    bad = spec().model_dump()
    bad["clauses"][0]["variants"] = ["rtp:grpo:v:missing"]
    with pytest.raises(ValidationError, match="unknown variant"):
        contract.Spec.model_validate(bad)


def test_ambiguous_clause_names_a_variant() -> None:
    bad = spec().model_dump()
    bad["clauses"][0]["variants"] = []
    with pytest.raises(ValidationError, match="names no variant"):
        contract.Spec.model_validate(bad)


def test_unresolved_clause_has_no_lean() -> None:
    bad = spec().model_dump()
    bad["clauses"][0]["evidence"] = "unresolved"
    with pytest.raises(ValidationError, match="unresolved"):
        contract.Spec.model_validate(bad)


def test_variant_options_distinct_and_default_known() -> None:
    contract.Variant(id="rtp:g:v:a", options=["x", "y"], default=None, reason="stated")
    with pytest.raises(ValidationError, match="at least 2 items"):
        contract.Variant(id="rtp:g:v:a", options=["x"], default=None, reason="stated")
    with pytest.raises(ValidationError, match="repeat"):
        contract.Variant(id="rtp:g:v:a", options=["x", "x"], default=None, reason="stated")
    with pytest.raises(ValidationError, match="not an option"):
        contract.Variant(id="rtp:g:v:a", options=["x", "y"], default="z", reason="stated")


def test_proved_property_names_its_theorem() -> None:
    with pytest.raises(ValidationError, match="names no lean theorem"):
        contract.Property(id="rtp:g:p1", statement="s", status="proved", axioms=[], lean=None)


def test_proved_and_refuted_claims_use_only_the_standard_axioms() -> None:
    std = ["propext", "Classical.choice", "Quot.sound"]
    contract.Property(id="rtp:g:p1", statement="s", status="proved", axioms=std, lean="t")
    contract.Property(id="rtp:g:p1", statement="s", status="proved", axioms=[], lean="t")
    contract.LeanRef(module="M", declaration="d", axioms=std)
    for extra in ["sorryAx", "Lean.ofReduceBool", "myAxiom"]:
        for status in ("proved", "refuted"):
            with pytest.raises(ValidationError, match=f"{status} property uses axioms beyond"):
                contract.Property(
                    id="rtp:g:p1", statement="s", status=status, axioms=[*std, extra], lean="t"
                )
        with pytest.raises(ValidationError, match="beyond the standard three"):
            contract.LeanRef(module="M", declaration="d", axioms=[extra])
    contract.Property(id="rtp:g:p1", statement="s", status="stated", axioms=["sorryAx"], lean=None)


def test_port_names_are_unique_and_roles_match_their_list() -> None:
    def port(name: str, role: str) -> contract.Port:
        return contract.Port.model_validate({"name": name, "shape": [], "role": role})

    contract.Signature(
        inputs=[port("x", "input"), port("m", "state")],
        parameters=[port("lr", "parameter")],
        outputs=[port("y", "output"), port("m", "state")],
    )
    for inputs, parameters, outputs in [
        ([port("x", "input"), port("x", "input")], [], []),
        ([port("x", "input")], [port("x", "parameter")], []),
        ([], [], [port("y", "output"), port("y", "state")]),
    ]:
        with pytest.raises(ValidationError, match="port names repeat"):
            contract.Signature(inputs=inputs, parameters=parameters, outputs=outputs)
    for inputs, parameters, outputs in [
        ([port("x", "output")], [], []),
        ([], [port("x", "input")], []),
        ([], [], [port("y", "parameter")]),
    ]:
        with pytest.raises(ValidationError, match="in the wrong list"):
            contract.Signature(inputs=inputs, parameters=parameters, outputs=outputs)


def test_repeated_part_ids_are_rejected() -> None:
    bad = spec().model_dump()
    bad["clauses"].append(bad["clauses"][0])
    with pytest.raises(ValidationError, match="repeat"):
        contract.Spec.model_validate(bad)


def test_each_id_field_takes_ids_of_its_kind() -> None:
    clause, variant = "rtp:grpo:c1", "rtp:grpo:v:lengthNorm"
    for part, field, value in [
        ("properties", "id", clause),
        ("clauses", "id", "rtp:grpo:p1"),
        ("variants", "id", clause),
        ("clauses", "variants", [clause]),
    ]:
        bad = spec().model_dump()
        bad[part][0][field] = value
        with pytest.raises(ValidationError, match="should match pattern"):
            contract.Spec.model_validate(bad)
    with pytest.raises(ValidationError, match="should match pattern"):
        contract.Vectors.model_validate({**vectors(), "assignment": {clause: "token"}})
    with pytest.raises(ValidationError, match="should match pattern"):
        contract.Verdict.model_validate(verdict(outcome="variant", assignment={clause: "none"}))
    with pytest.raises(ValidationError, match="should match pattern"):
        contract.Card.model_validate({**CARD, "variantNotes": {clause: "see"}})
    with pytest.raises(ValidationError, match="should match pattern"):
        contract.Localization(node=0, clause=variant, code="f.py:1")


def test_counts_are_natural_numbers_within_2_53() -> None:
    contract.Port(name="x", shape=["g", 2**53 - 1], role="input")
    contract.Tensor(shape=[0, 2], data=[])
    for bad in [-1, 2**53]:
        with pytest.raises(ValidationError):
            contract.Port(name="x", shape=[bad], role="input")
        with pytest.raises(ValidationError):
            contract.Generator(grid="g", singular=[], seed=bad)
        with pytest.raises(ValidationError):
            contract.Localization(node=bad, clause="rtp:grpo:c1", code="f.py:1")
    with pytest.raises(ValidationError, match="greater than or equal to 0"):
        contract.Tensor(shape=[-1, -1], data=["1"])
    with pytest.raises(ValidationError, match="greater than or equal to 0"):
        contract.Enclosure(shape=[-1, -1], lo=["0"], hi=["1"])


def test_schema_version_is_semver() -> None:
    for good in ["1.0.0", "0.12.3", "10.0.0"]:
        contract.Card.model_validate({**CARD, "schemaVersion": good})
    for bad in ["1.zzz", "1.0", "01.0.0", "1.0.0-rc.1", "1.0.0 "]:
        with pytest.raises(ValidationError, match="should match pattern"):
            contract.Card.model_validate({**CARD, "schemaVersion": bad})


def test_every_artifact_refuses_a_lone_surrogate() -> None:
    lone = chr(0xD800)
    docs = {
        "spec": {**spec().model_dump(mode="json"), "title": lone},
        "vectors": {**vectors(), "generator": {"grid": lone, "singular": [], "seed": 1}},
        "verdict": verdict(tolerance={**TOL, "id": lone}),
        "card": {**CARD, "summary": "a" + lone},
    }
    for name, doc in docs.items():
        with pytest.raises(ValidationError, match="surrogate code point"):
            contract.MODELS[name].model_validate(doc)


def test_extra_fields_are_rejected() -> None:
    bad = spec().model_dump()
    bad["mood"] = "fine"
    with pytest.raises(ValidationError):
        contract.Spec.model_validate(bad)


TOL = {  # an enclosure as rtp_conform names it, from 1.4.0
    "source": "enclosure",
    "id": "w",
    "theorem": "RunThePaper.Conform.within_sound",
    "width": "1/4294967296",
}


def verdict(**over: object) -> dict[str, object]:
    d: dict[str, object] = {
        "schemaVersion": contract.SCHEMA_VERSION,
        "specHash": H,
        "vectorsHash": None,
        "target": {
            "repository": "r",
            "commit": "c",
            "entry": "e",
            "framework": "torch",
            "version": "2",
        },
        "mode": "white",
        "outcome": "consistent",
        "assignment": None,
        "localization": None,
        "tolerance": dict(TOL),
        "inputsHash": H,
        "captureHash": H,
        "runHash": H,
    }
    d.update(over)
    return d


def test_verdict_outcome_rules() -> None:
    contract.Verdict.model_validate(verdict())
    with pytest.raises(ValidationError, match="localized"):
        contract.Verdict.model_validate(verdict(outcome="structural"))
    contract.Verdict.model_validate(
        verdict(
            outcome="structural",
            localization={"node": 3, "clause": "rtp:grpo:c1", "code": "f.py:10"},
        )
    )
    with pytest.raises(ValidationError, match="names the assignment"):
        contract.Verdict.model_validate(verdict(outcome="variant"))
    with pytest.raises(ValidationError, match="only a variant verdict"):
        contract.Verdict.model_validate(verdict(assignment={"rtp:grpo:v:lengthNorm": "none"}))
    with pytest.raises(ValidationError, match="no capture"):
        contract.Verdict.model_validate(verdict(mode="black"))
    contract.Verdict.model_validate(verdict(mode="black", captureHash=None, runHash=None))
    with pytest.raises(ValidationError, match="names its capture"):
        contract.Verdict.model_validate(verdict(captureHash=None))
    where = {"node": 3, "clause": "rtp:grpo:c1", "code": "f.py:10"}
    for outcome, over in [("consistent", {}), ("variant", {"assignment": {"rtp:grpo:v:a": "x"}})]:
        with pytest.raises(ValidationError, match="only a structural verdict is localized"):
            contract.Verdict.model_validate(verdict(outcome=outcome, localization=where, **over))


def test_a_white_verdict_names_its_run_from_1_3_0_and_a_black_one_none() -> None:
    v = contract.Verdict.model_validate(verdict())
    assert v.model_dump(mode="json")["runHash"] == H
    exported("verdict").validate(v.model_dump(mode="json"))
    with pytest.raises(ValidationError, match="names the run its capture is judged beside"):
        contract.Verdict.model_validate(verdict(runHash=None))
    old = contract.Verdict.model_validate(verdict(schemaVersion="1.2.0", runHash=None))
    assert "runHash" not in old.model_dump(mode="json")  # it hashes as it was written
    with pytest.raises(ValidationError, match="names no other"):
        contract.Verdict.model_validate(verdict(mode="black", captureHash=None))
    with pytest.raises(ValidationError, match="runHash"):
        contract.Verdict.model_validate(verdict(runHash="a run"))


def test_an_enclosure_names_its_theorem_and_width_from_1_4_0_and_a_proved_bound_neither() -> None:
    v = contract.Verdict.model_validate(verdict())
    assert v.model_dump(mode="json")["tolerance"] == TOL
    exported("verdict").validate(v.model_dump(mode="json"))
    bare = {"source": "enclosure", "id": "w"}
    with pytest.raises(ValidationError, match="names the theorem it rests on"):
        contract.Verdict.model_validate(verdict(tolerance=bare))
    old = contract.Verdict.model_validate(verdict(schemaVersion="1.3.0", tolerance=bare))
    assert old.model_dump(mode="json")["tolerance"] == bare  # it hashes as it was written
    for version in ("1.3.0", contract.SCHEMA_VERSION):
        for t in ({**bare, "theorem": TOL["theorem"]}, {**bare, "width": TOL["width"]}):
            with pytest.raises(ValidationError, match="its theorem and its width together"):
                contract.Verdict.model_validate(verdict(schemaVersion=version, tolerance=t))
    proved = {"source": "proved_bound", "id": "RunThePaper.Conform.apart_sound"}
    assert contract.Verdict.model_validate(verdict(tolerance=proved)).tolerance == (
        contract.Tolerance.model_validate(proved)
    )
    for version in ("1.3.0", contract.SCHEMA_VERSION):
        for t in ({**proved, "theorem": TOL["theorem"]}, {**proved, "width": "0"}):
            with pytest.raises(ValidationError, match="a proved bound is the theorem its id names"):
                contract.Verdict.model_validate(verdict(schemaVersion=version, tolerance=t))
    for bad in ({**TOL, "width": "2/4"}, {**TOL, "width": "0.5"}, {**TOL, "theorem": "a b"}):
        with pytest.raises(ValidationError):
            contract.Verdict.model_validate(verdict(tolerance=bad))


def test_a_structural_verdict_may_place_no_clause() -> None:
    bare = {"node": 3, "code": "f.py:10"}
    v = contract.Verdict.model_validate(verdict(outcome="structural", localization=bare))
    dumped = v.model_dump(mode="json")
    assert dumped["localization"] == bare  # no clause key, so it hashes as written
    exported("verdict").validate(dumped)
    placed = {**bare, "clause": "rtp:grpo:c1"}
    w = contract.Verdict.model_validate(verdict(outcome="structural", localization=placed))
    assert w.model_dump(mode="json")["localization"] == placed
    assert contract.Verdict.model_validate(w.model_dump(mode="json")) == w


def test_a_verdict_judged_at_an_assignment_names_it_and_is_no_variant() -> None:
    at = {"rtp:grpo:v:lengthNorm": "none"}
    v = contract.Verdict.model_validate(verdict(at=at))
    assert v.model_dump(mode="json")["at"] == at
    exported("verdict").validate(v.model_dump(mode="json"))
    assert "at" not in contract.Verdict.model_validate(verdict()).model_dump(mode="json")
    bads: list[dict[str, object]] = [{"at": {}}, {"at": at, "outcome": "variant", "assignment": at}]
    for bad in bads:
        with pytest.raises(ValidationError, match="judged at an assignment names it"):
            contract.Verdict.model_validate(verdict(**bad))


def test_an_unsupported_verdict_names_its_reason_and_no_tolerance() -> None:
    v = contract.Verdict.model_validate(
        verdict(outcome="unsupported", tolerance=None, reason="node 4 (relu): not evaluated")
    )
    assert v.model_dump(mode="json")["reason"] == "node 4 (relu): not evaluated"
    with pytest.raises(ValidationError, match="names its reason"):
        contract.Verdict.model_validate(verdict(outcome="unsupported", tolerance=None))
    with pytest.raises(ValidationError, match="names its tolerance"):
        contract.Verdict.model_validate(verdict(outcome="unsupported", reason="r"))
    for outcome in ("consistent", "numerical", "structural", "variant"):
        with pytest.raises(ValidationError, match="names its tolerance"):
            contract.Verdict.model_validate(verdict(outcome=outcome, tolerance=None))


def test_only_an_unsupported_verdict_names_a_reason() -> None:
    v = contract.Verdict.model_validate(verdict())
    assert "reason" not in v.model_dump(mode="json")  # a verdict without one hashes as written
    assert contract.Verdict.model_validate(v.model_dump(mode="json")) == v
    for outcome in ("consistent", "numerical", "structural", "variant"):
        with pytest.raises(ValidationError, match="names its reason, and only it"):
            contract.Verdict.model_validate(verdict(outcome=outcome, reason="r"))


def test_card_prose_has_no_numbers_and_review_binds_a_hash() -> None:
    card: dict[str, object] = {
        "schemaVersion": contract.SCHEMA_VERSION,
        "specHash": H,
        "summary": "the loss averages {clause:rtp:grpo:c1}",
        "variantNotes": {},
        "readingGuide": "start at {clause:rtp:grpo:c1}",
        "proseStatus": "unreviewed",
        "reviewHash": None,
    }
    contract.Card.model_validate(card)
    contract.Card.model_validate({**card, "summary": "{prop:rtp:grpo:p1} {variant:rtp:g:v:a}"})
    for number in ["2", chr(0x0663), chr(0x00BD), chr(0x00B3), chr(0x216B), chr(0xFF17)]:
        with pytest.raises(ValidationError, match="literal number"):
            contract.Card.model_validate({**card, "summary": "divide by " + number})
    for bad in ["{prop:0.001}", "{prop:x}", "{clause:rtp:grpo:p1}", "{variant:rtp:grpo:c1}"]:
        with pytest.raises(ValidationError, match="malformed"):
            contract.Card.model_validate({**card, "readingGuide": "see " + bad})
    with pytest.raises(ValidationError, match="reviewed hash"):
        contract.Card.model_validate({**card, "proseStatus": "human-reviewed"})
    with pytest.raises(ValidationError, match="reviewed hash"):
        contract.Card.model_validate({**card, "reviewHash": H})
    contract.Card.model_validate({**card, "proseStatus": "human-reviewed", "reviewHash": H})


def test_level_is_computed_from_the_engine() -> None:
    v = contract.Vectors(
        schemaVersion=contract.SCHEMA_VERSION,
        specHash=H,
        assignment={},
        format="exact",
        cases=[],
        generator=contract.Generator(grid="g", singular=[], seed=1),
        engine="lean_exact",
    )
    assert contract.level(v) == "certified"
    assert contract.level(v.model_copy(update={"engine": "lean_interval"})) == "enclosed"


def test_json_schema_is_deterministic_and_names_every_model() -> None:
    for name in ("spec", "vectors", "verdict", "card"):
        a = contract.json_schema(name)
        assert a == contract.json_schema(name)
        assert json.loads(a)["title"] == name.capitalize()


def vectors(data: object = "1/2") -> dict[str, object]:
    return {
        "schemaVersion": contract.SCHEMA_VERSION,
        "specHash": H,
        "assignment": {"rtp:grpo:v:lengthNorm": "token"},
        "format": "binary32",
        "cases": [
            {
                "inputs": {"logp": {"shape": [1], "data": [data]}},
                "outputs": {"loss": {"shape": [], "lo": ["-1/3"], "hi": ["7"]}},
            }
        ],
        "generator": {"grid": "g", "singular": ["zero mask"], "seed": 7},
        "engine": "lean_interval",
    }


CARD = {
    "schemaVersion": contract.SCHEMA_VERSION,
    "specHash": H,
    "summary": "the loss averages {clause:rtp:grpo:c1}",
    "variantNotes": {"rtp:grpo:v:lengthNorm": "see {variant:rtp:grpo:v:lengthNorm}"},
    "readingGuide": "start at {clause:rtp:grpo:c1}",
    "proseStatus": "human-reviewed",
    "reviewHash": H,
}


def exported(name: str) -> jsonschema.Draft202012Validator:
    return jsonschema.Draft202012Validator(json.loads(contract.json_schema(name)))


CASE = {
    "schemaVersion": contract.SCHEMA_VERSION,
    "spec": "rtp:grpo",
    "target": "pkg/t.py::f",
    "commit": "c",
    "mode": "white",
    "format": "binary64",
    "ports": {},
    "lower": [],
    "outcome": "structural",
    "clause": "rtp:grpo:c1",
    "node": 3,
    "assignments": [],
    "tolerances": [{"source": "proved_bound", "id": "RunThePaper.Conform.apart_sound"}],
    "source": "mutant",
}


def test_exported_schemas_are_valid_json_schema() -> None:
    assert {**contract.MODELS, "case": contract.BenchCase} == contract.SCHEMAS
    assert "case" not in contract.MODELS  # no kind latest.json may name
    for name in contract.SCHEMAS:
        jsonschema.Draft202012Validator.check_schema(json.loads(contract.json_schema(name)))


def test_documents_the_models_accept_pass_the_exported_schemas() -> None:
    docs = {
        "spec": spec().model_dump(mode="json"),
        "vectors": vectors(),
        "verdict": verdict(
            outcome="variant", assignment={"rtp:grpo:v:lengthNorm": "none"}, vectorsHash=H
        ),
        "card": CARD,
        "case": CASE,
    }
    assert docs.keys() == contract.SCHEMAS.keys()
    for name, doc in docs.items():
        contract.SCHEMAS[name].model_validate(doc)
        exported(name).validate(doc)


def test_floats_fail_the_models_and_the_exported_schemas() -> None:
    with pytest.raises(ValidationError):
        contract.Vectors.model_validate(vectors(data=0.5))
    with pytest.raises(jsonschema.ValidationError):
        exported("vectors").validate(vectors(data=0.5))


def test_exported_schemas_refuse_keys_the_models_refuse() -> None:
    clause = "rtp:grpo:c1"
    case = {"inputs": {"Logp": {"shape": [], "data": ["0"]}}, "outputs": {}}
    docs = [
        ("vectors", {**vectors(), "assignment": {clause: "token"}}),
        ("vectors", {**vectors(), "cases": [case]}),
        ("verdict", verdict(outcome="variant", assignment={clause: "none"})),
        ("card", {**CARD, "variantNotes": {clause: "see"}}),
        ("case", {**CASE, "node": -1}),
        ("case", {**CASE, "tolerances": [{**TOL, "id": "w", "more": 1}]}),
        ("case", {**CASE, "assignments": [{clause: "none"}]}),
    ]
    for name, doc in docs:
        with pytest.raises(ValidationError):
            contract.SCHEMAS[name].model_validate(doc)
        with pytest.raises(jsonschema.ValidationError):
            exported(name).validate(doc)


def test_specs_lists_each_entry_once() -> None:
    e = {
        "id": "rtp:grpo",
        "family": "grpo",
        "title": "t",
        "module": "RunThePaper.Spec.GRPO",
        "declaration": "RunThePaper.grpoLoss",
        "papers": [],
        "tags": ["loss"],
    }
    assert [x.id for x in contract.specs(json.dumps([e]))] == ["rtp:grpo"]
    with pytest.raises(ValueError, match="lists a spec id twice"):
        contract.specs(json.dumps([e, e]))
    for module in ("Probe.Spec", "RunThePaper.Checks.Commands", "RunThePaper.SpecX.A"):
        with pytest.raises(ValueError, match=r"is not a module of RunThePaper\.Spec"):
            contract.specs(json.dumps([{**e, "module": module}]))
    for doc in (e, 1, "rtp:grpo", None):
        with pytest.raises(TypeError, match="is a JSON list"):
            contract.specs(json.dumps(doc))
    bads: list[dict[str, object]] = [
        {"module": "Run The Paper"},
        {"declaration": ".f"},
        {"tags": ["Loss"]},
        {"id": "grpo"},
    ]
    for bad in bads:
        with pytest.raises(ValidationError):
            contract.specs(json.dumps([{**e, **bad}]))
