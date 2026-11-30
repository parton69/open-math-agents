import OddValuation17.Certificate074

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk600 : Certificate := (E (P (P (P (P (P (S (State.search 2023 2456 29 4) chunk591) D) D) (E (P (P (S (State.search 46529 58944 29 3) chunk593) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 129 D) D)) D) D) (E (J 187 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 151 D) D)) D) D) (E (J 237 D) D)) D) (E (J 439 D) D)) D)) D) (E (J 43 (P (P (P (P (P (P D D) (E (J 249 D) D)) D) D) (E (J 609 D) D)) D)) D)) D) D) (E (J 55 (P (P D (E (J 1243 D) D)) D)) D)) (E (J 63 D) D)) D) D) D))) D) (S (State.power 2023 2456 19 1 3) chunk597)) (E (P (P (P (P (P (S (State.search 34391 41760 29 4) chunk598) D) D) (E (P (P (S (State.search 790993 1002240 29 3) chunk599) D) D) D)) D) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 147 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 203 D) D)) (E (J 227 D) D)) D) D) (E (J 399 D) D)) D) D) D)) D) (E (J 51 (P (P (P (P (P (P D D) (E (J 333 D) D)) (E (J 407 D) D)) D) D) (E (J 1775 D) D))) D)) (E (J 53 (P (P (P (P (P D D) (E (J 529 D) D)) (E (J 745 D) D)) D) D)) D)) D) (E (J 63 (P (P D (E (J 1313 D) D)) D)) D)) D) D) (E (J 93 D) D)) (E (J 119 D) D)) D) D)) (E (J 23 (P D D)) D))) (E (P (P (P D (E (P D D) D)) D) (E (J 23 (P D D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk600 : (State.power 7 8 17 2 4).Closed :=
  checkCertificate_sound cert_chunk600 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk601 : Certificate := (P (P (P (P D (E (P D D) (E (P D D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 57 D) (E (J 59 D) D))) D) D) (E (P (P (P (P D D) (E (J 59 D) D)) D) D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 59 D) D)) D) D) D)) D) D))) (E (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 61 D) (E (J 63 D) D))) D) D) (E (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P D (E (J 61 D) (E (J 63 D) D))) D) D) (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 83 D) (E (J 87 D) D))) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 87 D) D)) D) D))) (E (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 87 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk601 : (State.search 91 112 41 4).Closed :=
  checkCertificate_sound cert_chunk601 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk602 : Certificate := (P (P (P (P (P (P (P D (E (P (P D D) D) (E (P (P D D) D) D))) D) D) (E (P (P (P (P (P (P (P D (E D (E (J 63 D) D))) (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 73 D) (E (J 75 D) D))) D) D) (E (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 75 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) (E (J 71 D) D))) (E (J 73 D) (E (J 75 D) D))) D) D) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 107 D) (E (J 111 (P D (E D D))) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) (E (J 89 D) D)) D) D) (E (J 113 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) (E (J 69 D) D))) D) D) (E (J 77 D) (E (J 77 D) D))) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 93 D) (E (J 97 D) D))) D) D) (E (J 121 D) (E (J 129 D) D))) D) (E (J 159 D) (E (J 173 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 71 D) D)) D) D) (E (J 79 D) D)) (E (J 83 D) D)) D) D) (E (J 99 D) D)) D) D) (E (J 131 D) D)) D) (E (J 175 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk602 : (State.search 3367 4256 41 3).Closed :=
  checkCertificate_sound cert_chunk602 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk603 : Certificate := (P (P (P (P (P (P (P D (E (P (P D D) (E (J 65 D) (E (J 67 D) D))) (E (P (P D D) (E (J 67 D) D)) D))) D) D) (E (P (P (P (P (P (P (P D (E D (E (J 69 D) D))) D) D) (E (J 75 D) (E (J 75 D) D))) (E (J 77 D) (E (J 79 D) D))) D) D) (E (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 79 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) (E (J 77 D) D))) D) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) (E (J 95 D) (E (J 99 D) D))) D) D) (E (J 117 D) (E (J 121 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk603 : (State.search 2821 3584 47 3).Closed :=
  checkCertificate_sound cert_chunk603 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk604 : Certificate := (P (P (P (S (State.search 2821 3584 47 3) chunk603) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) (E (J 87 D) D))) (E (J 87 D) (E (J 89 D) D))) D) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 111 D) (E (J 113 D) D))) (E (J 117 D) (E (J 121 D) D))) D) D) (E (J 151 D) (E (J 159 D) D))) D) D) (E (J 235 D) (E (J 263 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) (E (J 163 D) D)) D) D) (E (J 269 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 93 D) (E (J 95 D) D))) (E (J 97 D) (E (J 99 D) D))) D) (E (J 107 D) (E (J 109 D) D))) D) D) (E (J 125 D) (E (J 129 D) D))) (E (J 135 D) (E (J 141 D) D))) D) D) (E (J 181 D) (E (J 193 D) D))) D) D) (E (J 317 D) (E (J 369 D) D))) D) (E (J 829 D) (E (J 1473 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 113 D) D)) D) D) (E (J 135 D) D)) (E (J 147 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 389 D) D)) D) (E (J 1595 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk604 : (State.search 2821 3584 41 3).Closed :=
  checkCertificate_sound cert_chunk604 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk605 : Certificate := (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 103 D) (E (J 105 D) D))) D) (E (J 111 D) (E (J 111 D) D))) D) D) (E (J 125 D) (E (J 127 D) D))) (E (J 131 D) (E (J 133 D) D))) D) (E (J 147 D) (E (J 151 D) D))) D) D) (E (J 185 D) (E (J 195 D) D))) (E (J 207 D) (E (J 219 D) D))) D) D) (E (J 341 D) (E (J 387 D) D))) D) D) (E (J 1747 D) (E (J 7739 D) D)))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 137 D) D)) (E (J 143 D) D)) D) (E (J 163 D) D)) D) D) (E (J 215 D) D)) (E (J 243 D) D)) D) D) (E (J 449 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk605 : (State.power 2821 3584 37 1 2).Closed :=
  checkCertificate_sound cert_chunk605 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk606 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 69 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) (E (J 133 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 123 D) D)) (E (J 133 D) D)) D) D) (E (J 177 D) D)) D) D) (E (J 307 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) (E (J 119 D) D)) D) D) (E (J 143 D) D)) (E (J 157 D) D)) D) D) (E (J 221 D) D)) D) D) (E (J 467 D) D)) D) (E (J 5015 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk606 : (State.search 87451 111216 41 3).Closed :=
  checkCertificate_sound cert_chunk606 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk607 : Certificate := (P (P (P (P (P (S (State.search 91 112 41 4) chunk601) D) (E (P (S (State.search 3367 4256 41 3) chunk602) D) (E (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (J 115 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) (E (J 133 D) D)) D) (E (J 179 D) D)) D)) D) D))) D) D) (E (P (P (P (P (S (State.search 2821 3584 41 3) chunk604) D) (S (State.power 2821 3584 37 1 2) chunk605)) D) D) (E (P (P (P (P (S (State.search 87451 111216 41 3) chunk606) D) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 143 D) D)) (E (J 151 D) D)) D) (E (J 171 D) D)) D) D) (E (J 229 D) D)) (E (J 261 D) D)) D) D) (E (J 519 D) D)) D) D)) D)) D) D) (E (P (P (P D (E (J 47 D) D)) D) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk607 : (State.search 91 112 31 4).Closed :=
  checkCertificate_sound cert_chunk607 _ (by decide +kernel)

end OddValuation17
