import OddCofactor15.Certificate018
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk152 : Certificate := (P (P (P (P (P (P (S (State.search 2093 2688 59 3) chunk151) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 161 D) D)) D) D) (E (J 193 D) D)) (E (J 207 D) D)) D) (E (J 251 D) D)) D) D) (E (J 395 D) D)) (E (J 503 D) D)) D) D) D)) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) (E (J 225 D) D)) D) (E (J 259 D) D)) D) D) (E (J 353 D) D)) (E (J 409 D) D)) D) (E (J 619 D) D)) D) D) (E (J 5909 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk152 : (State.search 2093 2688 47 3).Closed :=
  checkCertificate_sound cert_chunk152 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk153 : Certificate := (P (P (P (P (P (S (State.search 2093 2688 47 3) chunk152) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 175 D) D)) D) (E (J 187 D) D)) (E (J 193 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 235 D) D)) D) D) D) (E (J 301 D) D)) D) D) (E (J 397 D) D)) D) (E (J 521 D) D)) D) D) (E (J 1125 D) D)) (E (J 1971 D) D)) D)) D)) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 219 D) D)) D) (E (J 235 D) D)) (E (J 245 D) D)) D) (E (J 269 D) D)) (E (J 283 D) D)) D) (E (J 319 D) D)) D) D) D) (E (J 451 D) D)) D) D) (E (J 709 D) D)) D) (E (J 1239 D) D)) D) D)) D)) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 499 D) D)) D) (E (J 593 D) D)) (E (J 661 D) D)) D) (E (J 867 D) D)) (E (J 1039 D) D)) D) (E (J 1791 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk153 : (State.search 2093 2688 37 3).Closed :=
  checkCertificate_sound cert_chunk153 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk154 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) (E (J 137 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) D) (E (J 153 D) D)) D) D) D) (E (J 179 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 169 D) D)) D) D) D) (E (J 199 D) D)) D) D) (E (J 237 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 189 D) D)) D) (E (J 205 D) D)) D) D) D) (E (J 251 D) D)) D) D) (E (J 315 D) D)) D) (E (J 389 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 203 D) D)) D) (E (J 221 D) D)) D) D) D) (E (J 279 D) D)) D) D) (E (J 359 D) D)) D) (E (J 457 D) D)) D) D) (E (J 863 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk154 : (State.search 1729 2240 71 3).Closed :=
  checkCertificate_sound cert_chunk154 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk155 : Certificate := (P (P (P (P (P (P (S (State.search 1729 2240 71 3) chunk154) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 233 D) D)) (E (J 245 D) D)) D) (E (J 271 D) D)) D) D) D) (E (J 361 D) D)) D) D) (E (J 511 D) D)) D) (E (J 737 D) D)) D) D) (E (J 3041 D) D))) D)) D) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 271 D) D)) D) (E (J 297 D) D)) (E (J 313 D) D)) D) (E (J 353 D) D)) (E (J 379 D) D)) D) (E (J 447 D) D)) D) D) D) (E (J 759 D) D)) D) D) (E (J 1949 D) D)) D)) D)) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 319 D) D)) D) (E (J 355 D) D)) (E (J 379 D) D)) D) (E (J 439 D) D)) (E (J 477 D) D)) D) (E (J 593 D) D)) D) D) D) (E (J 1299 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk155 : (State.search 1729 2240 59 3).Closed :=
  checkCertificate_sound cert_chunk155 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk156 : Certificate := (P (P (P (P (P (P (S (State.search 91 112 29 4) chunk150) D) D) (E (J 25 (P (P (P (P (P (S (State.search 2093 2688 37 3) chunk153) D) D) (E (J 173 D) (E (J 211 D) D))) (E (J 277 D) (E (J 409 D) D))) D)) (E (J 27 (P (P (P (P (P (P D D) (E (J 109 D) D)) D) D) (E (J 253 D) D)) (E (J 563 D) D))) D))) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 1729 2240 59 3) chunk155) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 801 D) D)) D) (E (J 1081 D) D)) (E (J 1325 D) D)) D) (E (J 2529 D) D)) (E (J 4877 D) D)) D)) D)) D) D) (E (J 129 D) D)) D) (E (J 173 D) D)) (E (J 213 D) D)) D) (E (J 479 D) (E (J 729 D) D))) D)) (E (J 37 (P (P (P D (E (J 317 D) D)) (E (J 493 D) D)) D)) D))) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 359 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P D (E (J 487 D) D)) (E (J 537 D) D)) D) (E (J 687 D) D)) D) D) D) D)) D) D) (E (J 91 (P (P (P (P (P (P (P D D) (E (J 801 D) D)) (E (J 947 D) D)) D) (E (J 1535 D) D)) D) D)) D)) D) (E (J 95 (P (P (P (P (P (P D (E (J 997 D) D)) D) (E (J 1553 D) D)) (E (J 2205 D) D)) D) (E (J 20373 D) D))) D)) D) D) (E (J 107 (P (P D D) (E (J 6839 D) D))) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 149 D) D)) (E (J 163 D) D)) D) D) (E (J 237 D) D)) D) D) (E (J 545 D) D)) D)) (E (J 49 D) (E (J 49 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk156 : (State.search 91 112 17 4).Closed :=
  checkCertificate_sound cert_chunk156 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk157 : Certificate := (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P (P D (E D D)) (E (J 45 D) D)) D) (E (J 51 D) D)) D) D) D)) D)) D) D) (E (P (P (P D (E (P D (E (P (P D D) D) D)) D)) D) D) D))) D) (S (State.power 7 8 19 1 4) chunk138)) (S (State.power 7 8 17 1 4) chunk145)) D) (E (P (S (State.search 91 112 17 4) chunk156) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (P D (E (J 1237 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 49 D) D)) (E (J 51 D) D)) D) (E (J 61 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 69 D) D)) D) D) (E (J 111 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 125 D) D)) D) (E (J 185 D) D)) D) D) (E (J 3921 D) D))) D)) D) (E (J 41 (P (P (P (P D D) (E (J 449 D) D)) D) (E (J 3563 D) D))) (E (J 47 D) D))) (E (J 55 D) (E (J 69 D) D))) D) (E (P (P (P (P D D) (E (J 43 D) D)) (E (J 57 D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk157 : (State.search 7 8 13 5).Closed :=
  checkCertificate_sound cert_chunk157 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk158 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P D (E (J 65 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 121 D) D)) D) D) (E (J 145 D) D)) (E (J 159 D) D)) D) D) (E (J 227 D) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk158 : (State.search 77 96 43 4).Closed :=
  checkCertificate_sound cert_chunk158 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk159 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 95 D) D)) D) (E (J 105 D) D)) D) D) (E (J 123 D) D)) (E (J 133 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) (E (J 175 D) D)) (E (J 193 D) D)) D) D) (E (J 303 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk159 : (State.search 3157 4032 47 3).Closed :=
  checkCertificate_sound cert_chunk159 _ (by decide +kernel)

end OddCofactor15
