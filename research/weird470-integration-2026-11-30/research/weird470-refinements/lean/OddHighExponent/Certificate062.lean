import OddHighExponent.Certificate061

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk496 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P (P D D) (E (P (P D (E (J 49 D) D)) D) D)) D)) D) (E (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) D) (E (J 55 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) D)) D) D)) D) D) D)) D)) D) D) (S (State.power 7 8 23 1 5) chunk491)) D) (E (P (P (P (P (S (State.search 133 160 29 5) chunk494) D) D) (E (P (P (P (P (P (P (P (P (S (State.search 3059 3840 41 4) chunk495) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 391 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 353 D) D)) D) (E (J 497 D) D)) D) D) (E (J 1779 D) D)) D)) D) D) (E (J 65 (P (P (P (P D (E (J 751 D) D)) (E (J 1051 D) D)) D) (E (J 8175 D) D))) D)) D) D) (E (J 79 D) D)) D) (E (J 93 D) D)) (E (J 103 D) D)) D) D)) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 71 D) D)) D) D) (E (J 79 D) D)) (E (J 83 D) D)) D) D) (E (J 99 D) D)) D) D) (E (J 131 D) D)) D) (E (J 179 D) D)) (E (J 223 D) D)) D) (E (J 531 D) D)) D)) D)) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 103 D) D)) D) D) (E (J 129 D) D)) D) D) (E (J 185 D) D)) D) (E (J 293 D) D)) (E (J 433 D) D)) D)) D)) D) D) (E (P (P (P D (E (J 39 D) D)) D) D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P D (E (J 41 D) D)) D) D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk496 : (State.search 7 8 19 6).Closed :=
  checkCertificate_sound cert_chunk496 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk497 : Certificate := (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P D (E (P (P D D) D) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E (J 69 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 79 D) D)) (E (J 83 D) D)) D) D) (E (J 97 D) D)) D) D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 73 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 81 D) D)) (E (J 83 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) (E (J 131 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (P D (E (J 75 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 111 D) D)) (E (J 119 D) D)) D) D) (E (J 153 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 119 D) D)) D) D) (E (J 143 D) D)) (E (J 155 D) D)) D) D) (E (J 219 D) D)) D) D) (E (J 457 D) D)) D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk497 : (State.search 119 144 37 5).Closed :=
  checkCertificate_sound cert_chunk497 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk498 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D (E (J 89 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 107 D) D)) (E (J 115 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 109 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 137 D) D)) (E (J 147 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 157 D) D)) D) D) (E (J 201 D) D)) (E (J 227 D) D)) D) D) (E (J 399 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 123 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 131 D) D)) D) D) (E (J 161 D) D)) (E (J 177 D) D)) D) D) D)) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P D D) (E (J 189 D) D)) D) D) (E (J 261 D) D)) (E (J 303 D) D)) D) D) (E (J 713 D) D)) D)) D)) D) (E (J 53 (P (P (P (P (P (P (P (P (P D (E (J 239 D) D)) D) (E (J 299 D) D)) D) D) (E (J 527 D) D)) (E (J 741 D) D)) D) D)) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 143 D) D)) D) D) (E (J 181 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 197 D) D)) D) D) (E (J 275 D) D)) (E (J 325 D) D)) D) D) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P D (E (J 283 D) D)) D) (E (J 369 D) D)) D) D) (E (J 793 D) D)) (E (J 1399 D) D)) D)) D)) D) (E (J 63 (P (P (P (P (P D (E (J 505 D) D)) (E (J 625 D) D)) D) (E (J 1297 D) D)) D)) D)) (E (J 67 (P (P (P (P D D) (E (J 1147 D) D)) (E (J 2033 D) D)) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk498 : (State.search 3689 4608 37 4).Closed :=
  checkCertificate_sound cert_chunk498 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk499 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (P (P D D) (E (J 111 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 141 D) D)) (E (J 153 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 141 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 151 D) D)) D) D) (E (J 193 D) D)) (E (J 217 D) D)) D) D) D)) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P D D) (E (J 235 D) D)) D) D) (E (J 359 D) D)) (E (J 445 D) D)) D) D) (E (J 2811 D) D))) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 169 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 181 D) D)) D) D) (E (J 247 D) D)) (E (J 285 D) D)) D) D) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P D (E (J 253 D) D)) D) (E (J 319 D) D)) D) D) (E (J 595 D) D)) (E (J 883 D) D)) D)) D)) D) (E (J 61 (P (P (P (P (P (P D (E (J 417 D) D)) (E (J 495 D) D)) D) (E (J 841 D) D)) D) D)) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 187 D) D)) D) D) D)) (E (P (P (P (P D (E (J 207 D) D)) D) D) (E (J 297 D) D)) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P D (E (J 267 D) D)) D) (E (J 343 D) D)) D) D) (E (J 679 D) D)) (E (J 1083 D) D)) D)) D)) D) D) (E (J 63 (P (P (P (P (P D (E (J 567 D) D)) (E (J 723 D) D)) D) (E (J 1805 D) D)) D)) D)) D) (E (J 73 (P D D)) D)) (E (J 79 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk499 : (State.search 3451 4320 37 4).Closed :=
  checkCertificate_sound cert_chunk499 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk500 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 373 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 433 D) D)) D) D) D)) (E (P (P (P (P D (E (J 569 D) D)) D) D) (E (J 3209 D) D)) D)) D) D) (E (J 67 (P (P D (E (J 1427 D) D)) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 65 (P (P D D) (E (J 2721 D) D))) D)) (E (J 67 (P D D)) D)) D) D) (E (J 77 D) D)) D) D) (E (J 95 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 69 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) (E (J 107 D) D)) D) (E (J 135 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 109 D) D)) D) D) (E (J 147 D) D)) D) (E (J 207 D) D)) (E (J 271 D) D)) D) D)) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 155 D) D)) (E (J 169 D) D)) D) D) (E (J 249 D) D)) D) D) (E (J 611 D) D)) D)) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) (E (J 151 D) D)) D) (E (J 173 D) D)) D) D) (E (J 233 D) D)) (E (J 267 D) D)) D) D) (E (J 543 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk500 : (State.search 2737 3456 29 4).Closed :=
  checkCertificate_sound cert_chunk500 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk501 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 119 144 37 5) chunk497) D) D) (E (P (P (S (State.search 3689 4608 37 4) chunk498) D) D) D)) (E (P (P (P (S (State.search 3451 4320 37 4) chunk499) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 65 (P (P (P D (E (J 913 D) D)) D) (E (J 3753 D) D))) D)) (E (J 67 (P (P D (E (J 1823 D) D)) D)) D)) D) D) (E (J 77 D) D)) D) D) (E (J 95 D) D)) D) (E (J 119 D) D)) (E (J 137 D) D)) D) (E (J 213 D) D)) D) D) D)) D)) D) D) (E (P (P (S (State.search 2737 3456 29 4) chunk500) D) D) (E (P (P (P D (E (J 51 D) D)) D) D) D))) D) (E (J 21 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 77 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 101 D) D)) D) D) (E (J 117 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 125 D) D)) D) D) (E (J 153 D) D)) (E (J 167 D) D)) D) D) (E (J 247 D) D)) D) D) (E (J 603 D) D)) D) D)) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 145 D) D)) D) D) (E (J 185 D) D)) (E (J 207 D) D)) D) D) (E (J 343 D) D)) D) D) (E (J 1823 D) D))) D)) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P D (E (J 197 D) D)) D) (E (J 235 D) D)) D) D) (E (J 359 D) D)) (E (J 449 D) D)) D) D) (E (J 2951 D) D))) D)) D) D) (E (J 71 (P (P D D) (E (J 2901 D) D))) D)) (E (J 83 D) (E (J 93 D) D))) D) D) (E (J 317 D) (E (J 751 D) D)))) (E (J 21 (P (P (P (P (P D (E (J 87 D) D)) (E (J 107 D) D)) D) D) (E (J 1955 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk501 : (State.search 119 144 19 5).Closed :=
  checkCertificate_sound cert_chunk501 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk502 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 57 (P (P D (E (J 955 D) D)) (E (J 1997 D) D))) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D (E (J 547 D) D)) D)) D) D) (E (J 61 (P D D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 61 (P D D)) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D (E (J 619 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) (E (J 105 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) (E (J 121 D) D)) D) (E (J 157 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 73 D) D)) (E (J 77 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) (E (J 95 D) D)) D) D) (E (J 115 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 109 D) D)) (E (J 117 D) D)) D) D) (E (J 149 D) D)) D) D) (E (J 233 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 125 D) D)) (E (J 133 D) D)) D) D) (E (J 181 D) D)) D) D) (E (J 317 D) D)) D) (E (J 827 D) D)) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P D (E (J 145 D) D)) D) D) (E (J 185 D) D)) (E (J 207 D) D)) D) D) (E (J 339 D) D)) D) D) (E (J 1745 D) D))) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk502 : (State.search 91 112 31 5).Closed :=
  checkCertificate_sound cert_chunk502 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk503 : Certificate := (P (P (P (P (S (State.search 91 112 31 5) chunk502) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 75 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 87 D) D)) (E (J 93 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 111 D) D)) (E (J 119 D) D)) D) D) (E (J 155 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) (E (J 157 D) D)) D) D) (E (J 223 D) D)) D) D) (E (J 475 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 1009 D) D)) D)) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P D D) (E (J 213 D) D)) D) D) (E (J 309 D) D)) (E (J 373 D) D)) D) D) (E (J 1279 D) D)) D)) D)) D) D) (E (J 67 (P (P D (E (J 2461 D) D)) D)) D)) D)) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 225 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 393 D) D)) (E (J 503 D) D)) D) D) D)) D) D) (E (J 59 (P (P (P (P (P D D) (E (J 617 D) D)) D) D) (E (J 5909 D) D))) D)) D) (E (J 67 (P D D)) D)) (E (J 73 D) D)) D) (E (J 91 D) D)) D) D) (E (J 173 D) D)) (E (J 277 D) (E (J 409 D) D))) D)) (E (J 27 (P (P D (E (J 253 D) D)) (E (J 563 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk503 : (State.search 91 112 23 5).Closed :=
  checkCertificate_sound cert_chunk503 _ (by decide +kernel)

end OddHighExponent
