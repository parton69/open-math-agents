import OddHighExponent.Certificate038

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk312 : Certificate := (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 59 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 87 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) (E (J 107 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) (E (J 121 D) D)) D) (E (J 157 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 175 D) D)) D) (E (J 267 D) D)) (E (J 377 D) D)) D) D)) D) D) (E (P (P (P D (E (P (P D (E (J 611 D) D)) D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk312 : (State.search 931 1140 31 4).Closed :=
  checkCertificate_sound cert_chunk312 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk313 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 63 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 103 D) D)) D) D) (E (J 139 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 163 D) D)) D) (E (J 239 D) D)) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 129 D) D)) D) D) (E (J 169 D) D)) D) D) (E (J 283 D) D)) D) (E (J 625 D) D)) (E (J 2039 D) D))) (E (J 41 D) D))) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 133 D) D)) D) (E (J 143 D) D)) D) D) (E (J 169 D) D)) (E (J 181 D) D)) D) (E (J 213 D) D)) D) D) (E (J 307 D) D)) (E (J 369 D) D)) D) D) (E (J 1225 D) D)) D)) (E (J 53 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk313 : (State.search 26999 34200 31 3).Closed :=
  checkCertificate_sound cert_chunk313 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk314 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E D D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 105 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 131 D) D)) (E (J 141 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 (P D D)) D)) D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) (E (J 131 D) D)) D) (E (J 149 D) D)) D) D) (E (J 189 D) D)) (E (J 211 D) D)) D) D) (E (J 351 D) D)) D) D) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 141 D) D)) D) D) (E (J 167 D) D)) (E (J 177 D) D)) D) (E (J 209 D) D)) D) D) (E (J 299 D) D)) (E (J 357 D) D)) D) D) (E (J 1091 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk314 : (State.search 21413 27360 43 3).Closed :=
  checkCertificate_sound cert_chunk314 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk315 : Certificate := (P (P (P (P (P (P (S (State.search 21413 27360 43 3) chunk314) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 135 D) D)) D) D) (E (J 153 D) D)) D) (E (J 169 D) D)) D) D) (E (J 203 D) D)) (E (J 221 D) D)) D) (E (J 271 D) D)) D) D) (E (J 445 D) D)) (E (J 589 D) D)) D) D)) D)) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 165 D) D)) D) (E (J 175 D) D)) D) D) D) (E (J 209 D) D)) D) D) (E (J 253 D) D)) D) (E (J 297 D) D)) D) D) (E (J 429 D) D)) (E (J 513 D) D)) D) (E (J 897 D) D)) D) D)) (E (J 65 D) D))) D) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 235 D) D)) (E (J 239 D) D)) D) D) D) D) (E (J 271 D) D)) (E (J 279 D) D)) D) D) (E (J 307 D) D)) D) (E (J 333 D) D)) D) D) D) D) D) D) (E (J 489 D) D)) D) (E (J 581 D) D)) (E (J 645 D) D)) D) (E (J 841 D) D)) (E (J 1003 D) D)) D) (E (J 1685 D) D)) D) D)) (E (J 101 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk315 : (State.search 21413 27360 31 3).Closed :=
  checkCertificate_sound cert_chunk315 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk316 : Certificate := (E (P (P (P (P (P (S (State.search 931 1140 31 4) chunk312) (E (S (State.search 26999 34200 31 3) chunk313) (E (P (P (P (P (P D D) (E (J 41 (P D (E (J 2223 D) D))) D)) D) D) (E (J 53 D) D)) D))) D) D) (E (P (P (P (S (State.search 21413 27360 31 3) chunk315) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 425 D) D)) D) D) (E (J 477 D) D)) (E (J 497 D) D)) D) D) D) D) (E (J 653 D) D)) (E (J 701 D) D)) D) D) (E (J 915 D) D)) D) (E (J 1171 D) D)) D) D) D) D) D) D)) (E (J 131 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 69 D) D)) D) D) (E (J 109 D) D)) (E (J 143 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (P D (E (J 113 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 177 D) D)) D) (E (J 271 D) D)) D)) D) (E (J 39 (P (P (P (P D (E (J 327 D) D)) D) (E (J 889 D) D)) (E (J 65825 D) D))) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (P (P D (E (J 217 D) D)) D) D)) (E (P (P (P D (E (J 287 D) D)) D) (E (J 649 D) D)) D)) D) (E (J 45 (P (P D D) (E (J 1103 D) D))) D)) D) D) (E (J 57 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) D)) D) (E (J 73 D) D)) D) D) (E (J 121 D) D)) (E (J 163 D) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk316 : (State.power 49 57 19 1 4).Closed :=
  checkCertificate_sound cert_chunk316 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk317 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 69 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 79 D) D)) (E (J 83 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 103 D) D)) D) D) (E (J 127 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 285 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) (E (J 209 D) D)) D) D) (E (J 417 D) D)) D) (E (J 2189 D) D)) D)) D) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 111 D) D)) D) (E (J 121 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) (E (J 165 D) D)) D) D) (E (J 217 D) D)) (E (J 245 D) D)) D) D) (E (J 457 D) D)) D) D)) (E (J 49 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk317 : (State.search 25823 32832 37 3).Closed :=
  checkCertificate_sound cert_chunk317 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk318 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 69 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 123 D) D)) (E (J 133 D) D)) D) D) (E (J 177 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) (E (J 131 D) D)) D) D) (E (J 163 D) D)) (E (J 179 D) D)) D) D) (E (J 269 D) D)) D) D) (E (J 741 D) D)) D) D)) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 129 D) D)) (E (J 137 D) D)) D) (E (J 153 D) D)) D) D) (E (J 199 D) D)) (E (J 223 D) D)) D) D) (E (J 383 D) D)) D) D) (E (J 4163 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk318 : (State.search 24157 30780 41 3).Closed :=
  checkCertificate_sound cert_chunk318 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk319 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 59 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (J 117 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) (E (J 133 D) D)) D) (E (J 181 D) D)) D)) D) D)) D) D) (E (P (P (S (State.search 25823 32832 37 3) chunk317) D) D) (E (P (P (P (P D D) (E (J 49 D) D)) D) D) D))) (E (P (P (P (P (P (S (State.search 24157 30780 41 3) chunk318) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 163 D) D)) D) D) (E (J 195 D) D)) (E (J 211 D) D)) D) (E (J 255 D) D)) D) D) (E (J 405 D) D)) (E (J 521 D) D)) D) D) (E (J 32509 D) D))) (E (J 55 D) D))) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 153 D) D)) (E (J 157 D) D)) D) D) (E (J 165 D) D)) D) (E (J 171 D) D)) D) D) D) D) D) D) (E (J 207 D) D)) D) (E (J 221 D) D)) (E (J 229 D) D)) D) (E (J 251 D) D)) (E (J 263 D) D)) D) (E (J 295 D) D)) D) D) D) (E (J 405 D) D)) D) D) (E (J 599 D) D)) D) (E (J 939 D) D)) D) D) (E (J 27181 D) D))) (E (J 77 D) D))) (E (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) D) D) (E (J 79 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk319 : (State.search 833 1026 29 4).Closed :=
  checkCertificate_sound cert_chunk319 _ (by decide +kernel)

end OddHighExponent
