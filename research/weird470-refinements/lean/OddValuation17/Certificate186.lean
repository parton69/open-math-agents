import OddValuation17.Certificate185

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1488 : Certificate := (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (J 167 D) D)) D) D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E (J 173 D) D)) D) (E (J 193 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 185 D) D)) D) (E (J 209 D) D)) D) D) (E (J 267 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 187 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 233 D) D)) D) (E (J 271 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 255 D) D)) D) (E (J 301 D) D)) D) D) (E (J 437 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 323 D) D)) D) (E (J 401 D) D)) D) D) (E (J 685 D) D)) (E (J 927 D) D)) D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1488 : (State.search 2639 3360 61 4).Closed :=
  checkCertificate_sound cert_chunk1488 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1489 : Certificate := (P (P (P (P (S (State.search 2639 3360 61 4) chunk1488) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 209 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 267 D) D)) D) (E (J 317 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 297 D) D)) D) (E (J 361 D) D)) D) D) (E (J 573 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 299 D) D)) D) D) (E (J 393 D) D)) D) (E (J 515 D) D)) D) D) (E (J 1095 D) D)) (E (J 1877 D) D)) D) D)) D) D) (E (J 75 (P (P (P (P (P (P (P (P D D) (E (J 525 D) D)) D) D) (E (J 911 D) D)) D) (E (J 2021 D) D)) D)) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 345 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 375 D) D)) D) D) (E (J 535 D) D)) D) (E (J 791 D) D)) D) D) D)) (E (J 73 (P (P (P (P (P (P (P (P D (E (J 437 D) D)) D) D) (E (J 673 D) D)) D) (E (J 1131 D) D)) D) D)) D)) D) (E (J 77 (P (P (P (P (P (P (P D D) (E (J 685 D) D)) D) D) (E (J 1519 D) D)) D) (E (J 18127 D) D))) D)) D) D) (E (J 87 (P (P (P (P D D) D) D) (E (J 65749 D) D))) D)) (E (J 93 (P D D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1489 : (State.search 2639 3360 53 4).Closed :=
  checkCertificate_sound cert_chunk1489 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1490 : Certificate := (P (P (P (P (P (S (State.search 2639 3360 53 4) chunk1489) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 515 D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 749 D) D)) D) D) (E (J 1877 D) D)) D) D)) D) D) (E (J 85 (P (P (P (P D D) D) (E (J 3237 D) D)) D)) D)) (E (J 89 (P (P D D) D)) D)) D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) (E (J 119 D) D)) D) D) (E (J 155 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 87 (P (P D D) (E (J 464279 D) D))) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 119 D) D)) D) D) (E (J 143 D) D)) (E (J 157 D) D)) D) D) (E (J 223 D) D)) D) D) (E (J 475 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1490 : (State.search 2639 3360 43 4).Closed :=
  checkCertificate_sound cert_chunk1490 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1491 : Certificate := (P (P (P (P (P (P (S (State.search 2639 3360 43 4) chunk1490) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 1009 D) D)) D)) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) (E (J 169 D) D)) (E (J 181 D) D)) D) (E (J 213 D) D)) D) D) (E (J 309 D) D)) (E (J 373 D) D)) D) D) (E (J 1279 D) D)) D)) D)) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 309 D) D)) D) D) (E (J 413 D) D)) D) (E (J 549 D) D)) D) D) (E (J 1269 D) D)) (E (J 2461 D) D)) D)) (E (J 73 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1491 : (State.search 2639 3360 31 4).Closed :=
  checkCertificate_sound cert_chunk1491 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1492 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 91 D) D)) D) D) (E (J 99 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) (E (J 97 D) D)) D) D) (E (J 109 D) D)) (E (J 113 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 129 D) D)) (E (J 137 D) D)) D) (E (J 155 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 113 D) D)) D) (E (J 123 D) D)) D) D) (E (J 139 D) D)) (E (J 147 D) D)) D) (E (J 169 D) D)) D) D) (E (J 225 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 145 D) D)) D) (E (J 159 D) D)) D) D) (E (J 191 D) D)) (E (J 207 D) D)) D) (E (J 251 D) D)) D) D) (E (J 393 D) D)) (E (J 503 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1492 : (State.search 2093 2688 53 4).Closed :=
  checkCertificate_sound cert_chunk1492 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1493 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2093 2688 53 4) chunk1492) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 189 D) D)) D) D) (E (J 223 D) D)) D) (E (J 259 D) D)) D) D) (E (J 353 D) D)) (E (J 407 D) D)) D) (E (J 617 D) D)) D) D) (E (J 5909 D) D))) D)) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 299 D) D)) D) D) (E (J 395 D) D)) D) (E (J 521 D) D)) D) D) (E (J 1125 D) D)) (E (J 1969 D) D)) D)) D)) (E (J 73 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 451 D) D)) D) D) (E (J 709 D) D)) D) (E (J 1239 D) D)) D) D)) D)) D) (E (J 91 (P (P (P D (E (J 1789 D) D)) D) D)) D)) D) D) (E (J 173 D) (E (J 211 D) D))) (E (J 277 D) (E (J 409 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1493 : (State.search 2093 2688 29 4).Closed :=
  checkCertificate_sound cert_chunk1493 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1494 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 237 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 315 D) D)) D) (E (J 389 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 357 D) D)) D) (E (J 457 D) D)) D) D) (E (J 863 D) D)) D)) D) (E (J 71 (P (P (P (P (P (P (P (P D D) D) (E (J 509 D) D)) D) (E (J 737 D) D)) D) D) (E (J 3041 D) D))) D)) D) D) (E (J 79 (P (P (P (P (P D (E (J 759 D) D)) D) D) (E (J 1949 D) D)) D)) D)) (E (J 83 (P (P (P D (E (J 1299 D) D)) D) D)) D)) D) D) (E (J 97 D) D)) D) D) (E (J 129 D) D)) D) (E (J 173 D) D)) (E (J 213 D) D)) D) (E (J 479 D) (E (J 729 D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1494 : (State.search 1729 2240 35 4).Closed :=
  checkCertificate_sound cert_chunk1494 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1495 : Certificate := (E (P (P (P (P (P (P (P (P (S (State.search 91 112 31 5) chunk1487) (E (S (State.search 2639 3360 31 4) chunk1491) (E (P (P (P D D) D) (E (J 75 D) D)) D))) D) D) (E (J 25 (P (S (State.search 2093 2688 29 4) chunk1493) D)) (E (J 27 (P (P (P (P (P (P D D) (E (J 109 D) D)) D) D) (E (J 253 D) D)) (E (J 563 D) D))) D))) D) (E (J 33 (S (State.search 1729 2240 35 4) chunk1494)) (E (J 37 (P (P (P D (E (J 317 D) D)) (E (J 493 D) D)) D)) (E (J 37 D) D)))) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 149 D) D)) (E (J 163 D) D)) D) D) (E (J 237 D) D)) D) D) (E (J 545 D) D)) D)) (E (J 49 D) (E (J 49 D) D)))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (P D (E (J 1237 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P D (E (J 51 D) D)) D) (E (J 61 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 69 D) D)) D) D) (E (J 111 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 125 D) D)) D) (E (J 185 D) D)) D) D) (E (J 3921 D) D))) D)) D) (E (J 41 (P (P (P D (E (J 449 D) D)) D) (E (J 3565 D) D))) (E (J 47 D) D))) (E (J 55 D) (E (J 69 D) D))) D) (E (P (P (P (P (P D (E (J 31 D) D)) D) (E (J 43 D) D)) (E (J 57 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1495 : (State.power 7 8 13 1 5).Closed :=
  checkCertificate_sound cert_chunk1495 _ (by decide +kernel)

end OddValuation17
