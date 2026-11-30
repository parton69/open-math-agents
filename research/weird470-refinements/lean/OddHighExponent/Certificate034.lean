import OddHighExponent.Certificate033

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk272 : Certificate := (P (P (P (P (S (State.search 1183 1464 37 4) chunk269) D) D) (E (P (P (P (P (S (State.search 36673 46848 41 3) chunk270) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) (E (J 143 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 159 D) D)) D) (E (J 169 D) D)) D) D) D) (E (J 201 D) D)) D) D) (E (J 239 D) D)) D) (E (J 279 D) D)) D) D) (E (J 393 D) D)) (E (J 463 D) D)) D) (E (J 751 D) D)) D) D)) D)) D) D) (E (P (P D D) D) D))) (E (P (P (P (P (P (P (S (State.search 34307 43920 43 3) chunk271) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) (E (J 159 D) D)) D) D) D) (E (J 185 D) D)) D) D) (E (J 217 D) D)) D) (E (J 251 D) D)) D) D) (E (J 337 D) D)) (E (J 387 D) D)) D) (E (J 571 D) D)) D) D) (E (J 3293 D) D))) D)) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 193 D) D)) D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 231 D) D)) (E (J 241 D) D)) D) (E (J 267 D) D)) D) D) D) (E (J 355 D) D)) D) D) (E (J 495 D) D)) D) (E (J 707 D) D)) D) D) (E (J 2579 D) D)) (E (J 138815 D) D))) D)) D) D) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 763 D) D)) D) (E (J 935 D) D)) D) D) D) D) D) D) (E (J 9769 D) D))) (E (J 125 D) D))) (E (P (P (P (P D (E (J 77 D) D)) D) D) (E (J 127 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk272 : (State.search 1183 1464 29 4).Closed :=
  checkCertificate_sound cert_chunk272 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk273 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) D) (E (J 113 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 155 D) D)) D) (E (J 171 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 145 D) D)) D) D) (E (J 165 D) D)) D) (E (J 183 D) D)) D) D) (E (J 227 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 123 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) (E (J 165 D) D)) D) D) (E (J 191 D) D)) D) (E (J 217 D) D)) D) D) (E (J 279 D) D)) (E (J 311 D) D)) D) D)) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) D) D) D) (E (J 219 D) D)) D) D) (E (J 265 D) D)) D) (E (J 315 D) D)) D) D) (E (J 467 D) D)) (E (J 569 D) D)) D) (E (J 1077 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk273 : (State.search 27209 35136 61 3).Closed :=
  checkCertificate_sound cert_chunk273 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk274 : Certificate := (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 27209 35136 61 3) chunk273) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 201 D) D)) D) D) D) (E (J 249 D) D)) D) D) (E (J 311 D) D)) D) (E (J 381 D) D)) D) D) (E (J 629 D) D)) (E (J 825 D) D)) D) (E (J 2621 D) D))) D)) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 221 D) D)) D) (E (J 239 D) D)) (E (J 249 D) D)) D) (E (J 273 D) D)) (E (J 289 D) D)) D) (E (J 327 D) D)) D) D) D) (E (J 467 D) D)) D) D) (E (J 749 D) D)) D) (E (J 1365 D) D)) D) D)) D)) D) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 467 D) D)) D) (E (J 549 D) D)) (E (J 607 D) D)) D) (E (J 775 D) D)) (E (J 911 D) D)) D) (E (J 1441 D) D)) D) D) D)) D)) D) (E (J 109 (P (P (P (P (P (P (P (P (P D (E (J 853 D) D)) D) D) D) D) D) D) (E (J 4913 D) D)) D)) D)) (E (J 125 (P (P D D) (E (J 15897 D) D))) D)) D) (E (J 185 D) (E (J 215 D) D))) D) D) (E (J 3921 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk274 : (State.search 27209 35136 25 3).Closed :=
  checkCertificate_sound cert_chunk274 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk275 : Certificate := (P (P (P (P (P (P (S (State.search 1183 1464 29 4) chunk272) D) D) (E (S (State.search 27209 35136 25 3) chunk274) (E (J 31 (P (P (P (P (P D (E (J 163 D) D)) D) (E (J 283 D) D)) D) D)) D))) D) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 265 D) D)) D)) D) (E (P (P (P D (E (J 297 D) D)) (E (J 315 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 357 D) D)) D) (E (J 411 D) D)) (E (J 445 D) D)) D) (E (J 543 D) D)) D) D) D) D)) D) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P D (E (J 463 D) D)) (E (J 501 D) D)) D) (E (J 613 D) D)) (E (J 693 D) D)) D) (E (J 963 D) D)) D) D) D) (E (J 8301 D) D))) D)) D) (E (J 93 (P (P (P (P (P (P (P (P (P D D) (E (J 641 D) D)) (E (J 719 D) D)) D) (E (J 971 D) D)) (E (J 1191 D) D)) D) (E (J 2301 D) D)) D)) D)) D) D) (E (J 101 (P (P (P (P (P (P D (E (J 1171 D) D)) D) (E (J 1879 D) D)) (E (J 2763 D) D)) D) (E (J 418911 D) D))) D)) (E (J 107 (P (P (P (P D D) (E (J 2113 D) D)) D) (E (J 6613 D) D))) D)) D) (E (J 117 D) D)) D) D) (E (J 141 D) D)) (E (J 153 D) D)) D) D) (E (J 217 D) D)) D) D) (E (J 449 D) D)) D) (E (J 3565 D) D))) (E (J 47 D) (E (J 47 D) D)))) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) (E (J 205 D) D)) D) D) (E (J 261 D) D)) (E (J 291 D) D)) D) (E (J 385 D) D)) D) D) (E (J 873 D) D)) (E (J 1671 D) D)) D)) (E (J 69 D) (E (J 71 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk275 : (State.search 1183 1464 17 4).Closed :=
  checkCertificate_sound cert_chunk275 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk276 : Certificate := (E (P (P (P (P (P (P (P (S (State.search 91 112 29 4) chunk253) D) D) (S (State.power 91 112 23 1 3) chunk258)) D) (S (State.power 91 112 19 1 3) chunk263)) (E (J 43 (P (P (P (P (P (P (P (S (State.search 1547 2016 59 3) chunk268) D) D) (E (J 237 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 997 D) D)) (E (J 1017 D) D)) D) (E (J 1063 D) D)) D) D) D) D) D) D) (E (J 1273 D) D)) D) D) D) D) (E (J 1503 D) D)) (E (J 1563 D) D)) D) (E (J 1699 D) D)) D) D) (E (J 1965 D) D)) (E (J 2075 D) D)) D) D) (E (J 2517 D) D)) D) D) (E (J 3239 D) D)) D) D) (E (J 4629 D) D)) D) D) D) D) (E (J 19465 D) D)) (E (J 59551 D) D))) (E (J 259 D) D))) D) D) (E (J 545 D) (E (J 719 D) D))) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 129 D) D)) D) (E (J 141 D) D)) D) D) (E (J 165 D) D)) (E (J 175 D) D)) D) (E (J 207 D) D)) D) D) (E (J 297 D) D)) (E (J 353 D) D)) D) D) (E (J 1075 D) D)) D)) (E (J 49 D) (E (J 49 D) D))))) D) (E (P (S (State.search 1183 1464 17 4) chunk275) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 2579 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 63 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 57 D) D)) (E (J 61 D) D)) D) (E (J 73 D) D)) D) D) (E (J 117 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) (E (J 115 D) D)) (E (J 133 D) D)) D) (E (J 201 D) D)) D) D)) D)) D) (E (J 43 (P (P (P (P D D) D) (E (J 555 D) D)) D)) (E (J 47 D) D))) (E (J 57 D) (E (J 71 D) D))) D) (E (P (P (P (P D D) (E (J 43 D) D)) (E (J 57 D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk276 : (State.power 7 8 13 1 4).Closed :=
  checkCertificate_sound cert_chunk276 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk277 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) (E (J 119 D) D))) D) D) (E (P (P (P (P (P D D) (E (J 113 D) D)) (E (J 119 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 121 D) D)) D) D) (E (J 145 D) (E (J 151 D) D))) (E (J 159 D) (E (J 165 D) D))) D) D) (E (J 227 D) (E (J 247 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) (E (J 171 D) D)) D) D) (E (J 251 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 95 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) D) (E (J 129 D) D)) D) D) (E (J 159 D) D)) (E (J 173 D) D)) D) D) (E (J 257 D) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk277 : (State.power 77 96 43 1 3).Closed :=
  checkCertificate_sound cert_chunk277 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk278 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 95 D) D)) D) (E (J 105 D) D)) D) D) (E (J 123 D) (E (J 127 D) D))) (E (J 133 D) (E (J 137 D) D))) D) D) (E (P (P (P (P (P D D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) (E (J 175 D) (E (J 183 D) D))) (E (J 193 D) (E (J 203 D) D))) D) D) (E (J 303 D) (E (J 339 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 149 D) D)) D) D) (E (J 189 D) D)) (E (J 211 D) D)) D) D) (E (J 349 D) D)) D) D) D))) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) (E (J 155 D) D)) (E (J 165 D) D)) D) (E (J 191 D) D)) D) D) (E (J 263 D) (E (J 283 D) D))) (E (J 307 D) (E (J 337 D) D))) D) D) (E (J 735 D) (E (J 989 D) D))) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 169 D) D)) (E (J 181 D) D)) D) (E (J 211 D) D)) D) D) (E (J 305 D) D)) (E (J 367 D) D)) D) D) (E (J 1201 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk278 : (State.search 3157 4032 43 3).Closed :=
  checkCertificate_sound cert_chunk278 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk279 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P D (E (J 65 D) D)) D)) D) D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) (E (J 97 D) D))) D) D) (E (P (P (P (P D (E (J 93 D) D)) (E (J 97 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P D (E (P D (E (J 79 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 93 D) D)) (E (J 99 D) D)) D) D) D)) D) D) D))) D) (S (State.power 77 96 43 1 3) chunk277)) (E (S (State.search 3157 4032 43 3) chunk278) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 87 D) D)) D) D) D)) (E (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 105 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) (E (J 143 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 127 D) D)) (E (J 135 D) D)) D) (E (J 151 D) D)) D) D) (E (J 193 D) D)) (E (J 217 D) D)) D) D) (E (J 367 D) D)) D) D) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 169 D) D)) (E (J 181 D) D)) D) (E (J 215 D) D)) D) D) (E (J 311 D) D)) (E (J 375 D) D)) D) D) (E (J 1283 D) D)) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk279 : (State.search 77 96 41 4).Closed :=
  checkCertificate_sound cert_chunk279 _ (by decide +kernel)

end OddHighExponent
