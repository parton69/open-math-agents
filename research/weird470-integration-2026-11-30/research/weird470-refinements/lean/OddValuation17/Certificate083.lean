import OddValuation17.Certificate082

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk664 : Certificate := (P (P (P (P (P (S (State.search 34307 43920 53 3) chunk663) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E D D)) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 141 D) D)) D) D) (E (J 167 D) D)) (E (J 177 D) D)) D) (E (J 209 D) D)) D) D) (E (J 299 D) D)) (E (J 357 D) D)) D) D) (E (J 1091 D) D)) D)) D)) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 153 D) D)) D) D) (E (J 175 D) D)) D) (E (J 195 D) D)) D) D) (E (J 245 D) D)) (E (J 271 D) D)) D) (E (J 349 D) D)) D) D) (E (J 707 D) D)) (E (J 1155 D) D)) D)) (E (J 57 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk664 : (State.search 34307 43920 43 3).Closed :=
  checkCertificate_sound cert_chunk664 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk665 : Certificate := (P (P (P (S (State.search 34307 43920 43 3) chunk664) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 159 D) D)) D) D) D) (E (J 185 D) D)) D) D) (E (J 217 D) D)) D) (E (J 251 D) D)) D) D) (E (J 337 D) D)) (E (J 387 D) D)) D) (E (J 571 D) D)) D) D) (E (J 3293 D) D))) (E (J 61 D) D))) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 147 D) D)) (E (J 149 D) D)) D) D) (E (J 157 D) D)) D) (E (J 163 D) D)) D) D) D) D) D) D) (E (J 193 D) D)) D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 231 D) D)) (E (J 241 D) D)) D) (E (J 267 D) D)) D) D) D) (E (J 355 D) D)) D) D) (E (J 495 D) D)) D) (E (J 707 D) D)) D) D) (E (J 2579 D) D)) (E (J 138717 D) D))) (E (J 73 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk665 : (State.search 34307 43920 37 3).Closed :=
  checkCertificate_sound cert_chunk665 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk666 : Certificate := (P (P (P (S (State.search 1183 1464 31 4) chunk662) (E (P (P (P (S (State.search 34307 43920 37 3) chunk665) D) D) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 271 D) D)) D) D) D) D) (E (J 293 D) D)) (E (J 299 D) D)) D) D) (E (J 317 D) D)) D) D) (E (J 339 D) D)) D) (E (J 357 D) D)) D) D) (E (J 389 D) D)) D) D) (E (J 431 D) D)) (E (J 449 D) D)) D) D) D) D) (E (J 573 D) D)) (E (J 609 D) D)) D) D) (E (J 763 D) D)) D) (E (J 935 D) D)) D) D) D) D) D) D) (E (J 9767 D) D))) (E (J 125 D) D))) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 77 D) D)) D) D) (E (J 127 D) D)) D))) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk666 : (State.search 1183 1464 25 4).Closed :=
  checkCertificate_sound cert_chunk666 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk667 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) D) (E (J 113 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 155 D) D)) D) (E (J 171 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 145 D) D)) D) D) (E (J 165 D) D)) D) (E (J 183 D) D)) D) D) (E (J 227 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk667 : (State.search 27209 35136 71 3).Closed :=
  checkCertificate_sound cert_chunk667 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk668 : Certificate := (P (P (P (P (P (S (State.search 27209 35136 71 3) chunk667) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 123 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) (E (J 165 D) D)) D) D) (E (J 191 D) D)) D) (E (J 217 D) D)) D) D) (E (J 279 D) D)) (E (J 311 D) D)) D) D)) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) D) D) D) (E (J 219 D) D)) D) D) (E (J 265 D) D)) D) (E (J 315 D) D)) D) D) (E (J 467 D) D)) (E (J 569 D) D)) D) (E (J 1077 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk668 : (State.search 27209 35136 61 3).Closed :=
  checkCertificate_sound cert_chunk668 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk669 : Certificate := (P (P (P (P (S (State.search 27209 35136 61 3) chunk668) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 201 D) D)) D) D) D) (E (J 249 D) D)) D) D) (E (J 311 D) D)) D) (E (J 381 D) D)) D) D) (E (J 629 D) D)) (E (J 825 D) D)) D) (E (J 2621 D) D))) D)) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 151 D) D)) D) D) D) D) (E (J 163 D) D)) (E (J 165 D) D)) D) D) (E (J 175 D) D)) D) (E (J 183 D) D)) D) D) D) D) D) D) (E (J 221 D) D)) D) (E (J 239 D) D)) (E (J 249 D) D)) D) (E (J 273 D) D)) (E (J 289 D) D)) D) (E (J 327 D) D)) D) D) D) (E (J 467 D) D)) D) D) (E (J 749 D) D)) D) (E (J 1365 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk669 : (State.search 27209 35136 53 3).Closed :=
  checkCertificate_sound cert_chunk669 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk670 : Certificate := (P (P (P (P (P (S (State.search 27209 35136 53 3) chunk669) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 185 D) D)) D) D) (E (J 193 D) D)) D) D) (E (J 201 D) D)) D) (E (J 207 D) D)) D) D) (E (J 217 D) D)) D) D) (E (J 229 D) D)) (E (J 235 D) D)) D) D) D) D) (E (J 263 D) D)) (E (J 271 D) D)) D) D) (E (J 299 D) D)) D) (E (J 321 D) D)) D) D) D) D) D) D) (E (J 467 D) D)) D) (E (J 549 D) D)) (E (J 607 D) D)) D) (E (J 775 D) D)) (E (J 911 D) D)) D) (E (J 1441 D) D)) D) D) D)) (E (J 93 D) D))) D) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 285 D) D)) (E (J 289 D) D)) D) D) (E (J 307 D) D)) D) D) (E (J 329 D) D)) D) (E (J 345 D) D)) D) D) (E (J 375 D) D)) D) D) (E (J 413 D) D)) (E (J 429 D) D)) D) D) D) D) (E (J 541 D) D)) (E (J 573 D) D)) D) D) (E (J 709 D) D)) D) (E (J 853 D) D)) D) D) D) D) D) D) (E (J 4913 D) D)) D)) (E (J 117 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk670 : (State.search 27209 35136 43 3).Closed :=
  checkCertificate_sound cert_chunk670 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk671 : Certificate := (E (J 29 (P (P (P (P (P (P (S (State.search 27209 35136 43 3) chunk670) (E (J 125 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 417 D) D)) (E (J 427 D) D)) D) D) (E (J 467 D) D)) D) D) (E (J 517 D) D)) D) (E (J 559 D) D)) D) D) (E (J 641 D) D)) D) D) (E (J 765 D) D)) (E (J 821 D) D)) D) D) D) D) (E (J 1355 D) D)) (E (J 1579 D) D)) D) D) (E (J 3317 D) D)) D) (E (J 15897 D) D))) (E (J 135 D) D))) D) (E (J 185 (P (P (P (P (P D D) (E (J 5973 D) D)) (E (J 8815 D) D)) D) D)) (E (J 215 D) D))) D) D) (E (J 3921 D) D))) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 107 D) D)) D) (E (J 137 D) D)) (E (J 163 D) D)) D) (E (J 283 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk671 : (State.power 1183 1464 23 1 3).Closed :=
  checkCertificate_sound cert_chunk671 _ (by decide +kernel)

end OddValuation17
