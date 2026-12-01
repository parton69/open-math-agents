import OddCofactor15.Certificate007
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk64 : Certificate := (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 141 D) D)) D) D) (E (J 149 D) D)) D) (E (J 155 D) D)) D) D) D) D) D) D) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 199 D) D)) D) (E (J 215 D) D)) (E (J 225 D) D)) D) (E (J 247 D) D)) D) D) D) (E (J 319 D) (E (J 333 D) D))) D) D) (E (J 429 D) (E (J 459 D) D))) D) (E (J 581 D) (E (J 639 D) D))) D) D) (E (J 1439 D) (E (J 1961 D) D))) (E (J 3181 D) (E (J 8419 D) D)))) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 229 D) D)) D) (E (J 249 D) D)) (E (J 259 D) D)) D) (E (J 287 D) D)) (E (J 303 D) D)) D) (E (J 345 D) D)) D) D) D) (E (J 505 D) D)) D) D) (E (J 851 D) D)) D) (E (J 1745 D) D)) D)) (E (J 75 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk64 : (State.power 85 108 29 1 2).Closed :=
  checkCertificate_sound cert_chunk64 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk65 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 355 D) D)) D) (E (J 359 D) D)) (E (J 361 D) D)) D) D) D) D) (E (J 373 D) D)) D) D) (E (J 381 D) D)) D) D) D) D) D) D) (E (J 401 D) D)) D) (E (J 407 D) D)) (E (J 411 D) D)) D) (E (J 417 D) D)) D) D) D) D) D) D) (E (J 447 D) D)) D) D) D) D) (E (J 473 D) D)) (E (J 477 D) D)) D) (E (J 489 D) D)) D) D) (E (J 509 D) D)) (E (J 517 D) D)) D) D) (E (J 541 D) D)) D) D) (E (J 567 D) D)) D) D) (E (J 599 D) D)) D) D) D) D) (E (J 665 D) D)) (E (J 681 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk65 : (State.search 1955 2592 235 2).Closed :=
  checkCertificate_sound cert_chunk65 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk66 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 71 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 83 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 131 D) D)) (E (J 141 D) D)) D) D) (E (J 193 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) (E (J 175 D) D)) (E (J 193 D) D)) D) D) (E (J 307 D) D)) D) D) (E (J 1115 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk66 : (State.search 1445 1842 43 3).Closed :=
  checkCertificate_sound cert_chunk66 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk67 : Certificate := (P (P (P (S (State.search 1445 1842 43 3) chunk66) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) (E (J 165 D) D)) D) D) (E (J 217 D) D)) (E (J 247 D) D)) D) D) (E (J 465 D) D)) D) D)) D)) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) D) D) D) (E (J 141 D) D)) D) D) (E (J 159 D) D)) D) (E (J 175 D) D)) D) D) (E (J 213 D) D)) (E (J 233 D) D)) D) (E (J 289 D) D)) D) D) (E (J 497 D) D)) (E (J 683 D) D)) D) D)) (E (J 55 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk67 : (State.search 1445 1842 37 3).Closed :=
  checkCertificate_sound cert_chunk67 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk68 : Certificate := (P (P (P (P (S (State.search 1445 1842 37 3) chunk67) D) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 153 D) D)) D) D) D) D) (E (J 165 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 187 D) D)) D) D) D) D) D) D) (E (J 227 D) D)) D) (E (J 245 D) D)) (E (J 257 D) D)) D) (E (J 283 D) D)) (E (J 299 D) D)) D) (E (J 341 D) D)) D) D) D) (E (J 495 D) D)) D) D) (E (J 823 D) D)) D) (E (J 1633 D) D)) D)) (E (J 81 D) D))) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) D) D) (E (J 257 D) D)) (E (J 265 D) D)) D) D) (E (J 291 D) D)) D) (E (J 313 D) D)) D) D) D) D) D) D) (E (J 449 D) D)) D) (E (J 525 D) D)) (E (J 575 D) D)) D) (E (J 727 D) D)) (E (J 843 D) D)) D) (E (J 1279 D) D)) D) D) D)) (E (J 99 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk68 : (State.search 1445 1842 29 3).Closed :=
  checkCertificate_sound cert_chunk68 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk69 : Certificate := (E (J 19 (P (P (P (P (P (P (P (P (P (P (S (State.search 85 108 41 3) chunk61) D) (S (State.power 85 108 37 1 2) chunk62)) D) D) (S (State.power 85 108 31 1 2) chunk63)) (S (State.power 85 108 29 1 2) chunk64)) D) D) (E (J 175 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 1955 2592 235 2) chunk65) (E (J 735 D) D)) D) (E (J 777 D) D)) (E (J 801 D) D)) D) (E (J 855 D) D)) D) D) D) D) D) (E (J 1093 D) D)) D) D) D) D) D) (E (J 1587 D) D)) (E (J 1725 D) D)) D) (E (J 2107 D) D)) (E (J 2377 D) D)) D) D) D) D) (E (J 7523 D) D)) (E (J 13983 D) D)) D)) (E (J 259 D) (E (J 265 D) D)))) D)) (E (J 21 (P (P (P (S (State.search 1445 1842 29 3) chunk68) D) D) (E (J 419 D) (E (J 1753 D) D)))) (E (J 21 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (J 45 (P (P (P D D) D) (E (J 1417 D) D))) D)) (E (J 47 (P (P (P D (E (J 511 D) D)) D) D)) D)) D) (E (J 53 (P D D)) D)) D) D) (E (J 75 D) D)) (E (J 91 D) D)) D) D) (E (J 455 D) D))) (E (J 21 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk69 : (State.power 5 6 17 1 3).Closed :=
  checkCertificate_sound cert_chunk69 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk70 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 101 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 105 D) D)) D) (E (J 111 D) D)) D) D) D) (E (J 123 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 135 D) D)) D) D) D) (E (J 153 D) D)) D) D) (E (J 175 D) D)) D) (E (J 197 D) D)) D) D) (E (P D D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk70 : (State.search 65 84 73 3).Closed :=
  checkCertificate_sound cert_chunk70 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk71 : Certificate := (P (P (P (S (State.search 65 84 73 3) chunk70) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) (E (J 163 D) D)) D) D) (E (J 189 D) D)) D) (E (J 213 D) D)) D) D) (E (J 273 D) (E (J 287 D) D))) (E (P (P (P D D) D) (E (J 289 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) (E (J 223 D) D)) D) (E (J 259 D) D)) D) D) (E (J 353 D) (E (J 377 D) D))) (E (J 407 D) (E (J 443 D) D))) D) (E (P (P (P (P (P (P D (E (J 275 D) D)) D) D) (E (J 383 D) D)) (E (J 447 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk71 : (State.search 65 84 67 3).Closed :=
  checkCertificate_sound cert_chunk71 _ (by decide +kernel)

end OddCofactor15
