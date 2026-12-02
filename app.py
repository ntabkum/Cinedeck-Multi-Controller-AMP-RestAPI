# Source - https://stackoverflow.com/q/77103147
# Posted by UGN, modified by community. See post 'Timeline' for change history
# Retrieved 2026-11-29, License - CC BY-SA 4.0

from flask import Flask, render_template, Response, request
from flask_sse import sse
import time
import json
import socket
